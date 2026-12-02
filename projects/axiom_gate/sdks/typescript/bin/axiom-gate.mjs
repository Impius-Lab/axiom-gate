#!/usr/bin/env node
import { spawn, spawnSync } from "node:child_process";
import { createHash, randomBytes } from "node:crypto";
import {
  accessSync,
  chmodSync,
  constants as fsConstants,
  existsSync,
  lstatSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  realpathSync,
  renameSync,
  rmSync,
  statSync,
  writeFileSync,
} from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const SELF_PATH = realpathSafe(fileURLToPath(import.meta.url));
const IS_WIN = process.platform === "win32";
const GATE_EXE = IS_WIN ? "axiom-gate.exe" : "axiom-gate";
const AXIOM_EXE = IS_WIN ? "axiom.exe" : "axiom";

export const PINNED_RELEASE_REPO = "Impius-Lab/axiom-gate";
export const PINNED_RELEASE_VERSION = "v0.1.1";
export const PINNED_RELEASE_SHA256_BY_VERSION = Object.freeze({
  "v0.1.1": Object.freeze({
    "axiom-gate-linux-x86_64.tar.gz":
      "088f1ef2feb581ddc9d842c6bd47e130d673218ea51e304d2a00c0e2eb44b236",
    "axiom-gate-macos-aarch64.tar.gz":
      "5728b56abbad7cbfba46ddb7e750ffac80033917090e39c66f90f8054c385e5c",
    "axiom-gate-macos-x86_64.tar.gz":
      "cca52998439a6b688d2ec5334b61c6fef54a49ce2ad0a95b80c288b246878aba",
    "axiom-gate-windows-x86_64.zip":
      "5f583ef38ee0e22275f8efa14289bdbf75270512479df9e17177ce56f91049e5",
  }),
  "v0.1.0": Object.freeze({
    "axiom-gate-linux-x86_64.tar.gz":
      "8860212ef1df0a36125b75f6d64c87e85d280eb6d389590970bc6e38fcd89acd",
    "axiom-gate-macos-aarch64.tar.gz":
      "f1a7efe7cbce503a1d4d2d135acffecc3e6094f6344e938a50385345a0a6cfcb",
    "axiom-gate-macos-x86_64.tar.gz":
      "67d3b57ac1309ad3f9bbd9609faee3cc41735c7fcc297164bbaf60d831041695",
    "axiom-gate-windows-x86_64.zip":
      "c667b076330635ec8eef5d4c020df6d8e00aa314c7fdfb76c287fdf4f8ecb3c5",
  }),
});
export const PINNED_RELEASE_SHA256 =
  PINNED_RELEASE_SHA256_BY_VERSION[PINNED_RELEASE_VERSION] ?? Object.freeze({});

const REPO_RE = /^[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+$/;
const VERSION_RE = /^(latest|v[0-9]+\.[0-9]+\.[0-9]+([-.][A-Za-z0-9.]+)?)$/;
const MAX_REDIRECTS = 5;

function realpathSafe(p) {
  try {
    return realpathSync(p);
  } catch {
    return path.resolve(p);
  }
}

export function validateRepo(repo) {
  const cleaned = String(repo ?? "").trim();
  if (!REPO_RE.test(cleaned) || cleaned.includes("..")) {
    throw new Error(
      `Invalid AXIOM_GATE_REPO '${repo}'; expected 'owner/repo' matching ${REPO_RE}`,
    );
  }
  return cleaned;
}

export function validateVersion(version) {
  const cleaned = String(version ?? "").trim();
  if (!VERSION_RE.test(cleaned) || cleaned.includes("..")) {
    throw new Error(
      `Invalid AXIOM_GATE_VERSION '${version}'; expected 'latest' or semver tag like 'v0.1.0'`,
    );
  }
  return cleaned;
}

export function isSafeArchiveMember(entryName) {
  if (!entryName || entryName.startsWith("/") || entryName.startsWith("\\")) {
    return false;
  }
  const normalized = entryName.replace(/\\/g, "/");
  const firstSegment = normalized.split("/", 1)[0] ?? "";
  if (firstSegment.includes(":")) {
    return false;
  }
  const parts = normalized.split("/").filter((p) => p !== "" && p !== ".");
  if (parts.length === 0 || parts.some((p) => p === "..")) {
    return false;
  }
  return true;
}

export async function fetchHttpsBuffer(initialUrl, options = {}) {
  const maxRedirects = options.maxRedirects ?? MAX_REDIRECTS;
  const timeoutMs = options.timeoutMs ?? 60_000;
  const fetchImpl = options.fetchImpl ?? fetch;

  let currentUrl = new URL(initialUrl);
  if (currentUrl.protocol !== "https:") {
    throw new Error(`Refusing non-HTTPS download URL: '${currentUrl.href}'`);
  }

  for (let hop = 0; hop <= maxRedirects; hop += 1) {
    const res = await fetchImpl(currentUrl.href, {
      redirect: "manual",
      signal: AbortSignal.timeout(timeoutMs),
      headers: { "User-Agent": "axiom-gate-node/0.1.2" },
    });

    if (res.status >= 300 && res.status < 400) {
      const loc = res.headers.get("location");
      if (!loc) {
        throw new Error(`Redirect HTTP ${res.status} without Location header from ${currentUrl.href}`);
      }
      const nextUrl = new URL(loc, currentUrl);
      if (nextUrl.protocol !== "https:") {
        throw new Error(
          `Refusing non-HTTPS redirect from '${currentUrl.href}' to '${nextUrl.href}'`,
        );
      }
      if (hop === maxRedirects) {
        throw new Error(`Exceeded maximum HTTPS redirects (${maxRedirects})`);
      }
      currentUrl = nextUrl;
      continue;
    }

    if (!res.ok) {
      throw new Error(`Failed downloading ${currentUrl.href} (HTTP ${res.status})`);
    }
    return Buffer.from(await res.arrayBuffer());
  }

  throw new Error(`Exceeded maximum HTTPS redirects (${maxRedirects})`);
}

async function loadSharedResolver() {
  const binDir = path.dirname(SELF_PATH);
  const candidates = [
    path.resolve(binDir, "../dist/resolver.js"),
    path.resolve(binDir, "../dist-test/src/resolver.js"),
  ];
  for (const cand of candidates) {
    if (existsSync(cand)) {
      return await import(pathToFileURL(cand).href);
    }
  }
  return null;
}

function isExecutableFileFallback(filePath) {
  if (!existsSync(filePath)) return false;
  try {
    if (!statSync(filePath).isFile()) return false;
    accessSync(filePath, IS_WIN ? fsConstants.F_OK : fsConstants.X_OK);
    return true;
  } catch {
    return false;
  }
}

function isScriptShimFallback(filePath) {
  const lower = filePath.toLowerCase();
  if (
    lower.endsWith(".mjs") ||
    lower.endsWith(".cjs") ||
    lower.endsWith(".js") ||
    lower.endsWith(".cmd") ||
    lower.endsWith(".bat") ||
    lower.endsWith(".ps1") ||
    lower.endsWith(".py")
  ) {
    return true;
  }
  if (lower.includes(`${path.sep}node_modules${path.sep}.bin${path.sep}`)) {
    return true;
  }
  try {
    const head = readFileSync(filePath).subarray(0, 128).toString("utf8").toLowerCase();
    if (head.startsWith("#!") && (head.includes("node") || head.includes("python") || head.includes("sh"))) {
      return true;
    }
  } catch {
    return false;
  }
  return false;
}

function findNativeOnPathFallback(exeName) {
  const rawPath = process.env.PATH ?? "";
  for (const dir of rawPath.split(path.delimiter)) {
    if (!dir) continue;
    const candidate = path.join(dir, exeName);
    if (!isExecutableFileFallback(candidate)) continue;
    const resolved = realpathSafe(candidate);
    if (resolved === SELF_PATH) continue;
    if (isScriptShimFallback(resolved)) continue;
    return resolved;
  }
  return null;
}

function findInWorkspaceReleaseFallback(exeNames) {
  const starts = [process.cwd(), path.dirname(SELF_PATH)];
  const visited = new Set();
  for (const start of starts) {
    let cur = path.resolve(start);
    while (true) {
      if (!visited.has(cur)) {
        visited.add(cur);
        for (const exeName of exeNames) {
          const candidate = path.join(cur, "target", "release", exeName);
          if (isExecutableFileFallback(candidate) && !isScriptShimFallback(candidate)) {
            return candidate;
          }
        }
      }
      const parent = path.dirname(cur);
      if (parent === cur) break;
      cur = parent;
    }
  }
  return null;
}

function cachedBinaryPath() {
  return path.join(os.homedir(), ".axiom-gate", "bin", GATE_EXE);
}

function platformArchiveName() {
  if (process.platform === "linux" && process.arch === "x64") {
    return { archive: "axiom-gate-linux-x86_64.tar.gz", format: "tar.gz" };
  }
  if (process.platform === "darwin" && process.arch === "arm64") {
    return { archive: "axiom-gate-macos-aarch64.tar.gz", format: "tar.gz" };
  }
  if (process.platform === "darwin" && process.arch === "x64") {
    return { archive: "axiom-gate-macos-x86_64.tar.gz", format: "tar.gz" };
  }
  if (process.platform === "win32" && process.arch === "x64") {
    return { archive: "axiom-gate-windows-x86_64.zip", format: "zip" };
  }
  return null;
}

function atomicInstallBinary(srcFile, destFile) {
  const destDir = path.dirname(destFile);
  mkdirSync(destDir, { recursive: true });
  const tmpDest = path.join(
    destDir,
    `.${path.basename(destFile)}.tmp-${process.pid}-${randomBytes(6).toString("hex")}`,
  );
  try {
    writeFileSync(tmpDest, readFileSync(srcFile));
    if (!IS_WIN) {
      chmodSync(tmpDest, 0o755);
    }
    renameSync(tmpDest, destFile);
  } catch (err) {
    try {
      rmSync(tmpDest, { force: true });
    } catch {
      // ignore cleanup error
    }
    throw err;
  }
}

async function downloadVerifiedBinary() {
  const spec = platformArchiveName();
  if (!spec) {
    throw new Error(
      `No prebuilt axiom-gate binary for ${process.platform}/${process.arch}. Build from source: cargo build --release -p axiom-gate-cli`,
    );
  }

  const repo = validateRepo(process.env.AXIOM_GATE_REPO?.trim() || PINNED_RELEASE_REPO);
  const version = validateVersion(process.env.AXIOM_GATE_VERSION?.trim() || PINNED_RELEASE_VERSION);
  const baseUrl =
    version === "latest"
      ? `https://github.com/${repo}/releases/latest/download`
      : `https://github.com/${repo}/releases/download/${version}`;

  const tmpDir = mkdtempSync(path.join(os.tmpdir(), "axiom-gate-dl-"));
  try {
    const versionPins =
      repo === PINNED_RELEASE_REPO ? PINNED_RELEASE_SHA256_BY_VERSION[version] : undefined;
    let expectedSha = versionPins?.[spec.archive] ?? null;

    if (!expectedSha) {
      const sumsBuf = await fetchHttpsBuffer(`${baseUrl}/SHA256SUMS.txt`, { timeoutMs: 30_000 });
      const sumsText = sumsBuf.toString("utf8");
      for (const line of sumsText.split(/\r?\n/)) {
        const m = line.match(/^\s*([0-9a-fA-F]{64})\s+\*?(.+?)\s*$/);
        if (m && m[2] === spec.archive) {
          expectedSha = m[1].toLowerCase();
          break;
        }
      }
      if (!expectedSha) {
        throw new Error(`${spec.archive} missing from SHA256SUMS.txt; refusing unverified download`);
      }
    }

    const buf = await fetchHttpsBuffer(`${baseUrl}/${spec.archive}`, { timeoutMs: 120_000 });
    const actualSha = createHash("sha256").update(buf).digest("hex").toLowerCase();
    if (actualSha !== expectedSha) {
      throw new Error(
        `SHA-256 verification failed for ${spec.archive}: expected=${expectedSha} actual=${actualSha}`,
      );
    }

    const archivePath = path.join(tmpDir, spec.archive);
    const extractDir = path.join(tmpDir, "extract");
    mkdirSync(extractDir, { recursive: true });
    writeFileSync(archivePath, buf);

    const extractedBin = path.join(extractDir, GATE_EXE);
    if (spec.format === "tar.gz") {
      const list = spawnSync("tar", ["-tzf", archivePath], {
        stdio: "pipe",
        encoding: "utf8",
      });
      if (list.status !== 0) {
        throw new Error(`tar listing failed: ${list.stderr || list.stdout}`);
      }
      const entries = list.stdout
        .split(/\r?\n/)
        .map((s) => s.trim())
        .filter((s) => s.length > 0);
      let targetEntry = null;
      for (const entry of entries) {
        if (!isSafeArchiveMember(entry)) {
          throw new Error(`Unsafe archive member in ${spec.archive}: '${entry}'`);
        }
        const norm = entry.replace(/^\.\//, "");
        if (norm === GATE_EXE) {
          targetEntry = entry;
        }
      }
      if (!targetEntry) {
        throw new Error(`Archive ${spec.archive} missing ${GATE_EXE}`);
      }
      const tar = spawnSync("tar", ["-xzf", archivePath, "-C", extractDir, "--", targetEntry], {
        stdio: "pipe",
        encoding: "utf8",
      });
      if (tar.status !== 0) {
        throw new Error(`tar extraction failed: ${tar.stderr || tar.stdout}`);
      }
      if (!existsSync(extractedBin) || !lstatSync(extractedBin).isFile()) {
        throw new Error(`Extracted ${GATE_EXE} is missing or not a regular file`);
      }
    } else {
      const psScript = [
        "$ErrorActionPreference = 'Stop'",
        "Add-Type -AssemblyName System.IO.Compression.FileSystem",
        `$zip = [System.IO.Compression.ZipFile]::OpenRead('${archivePath.replace(/'/g, "''")}')`,
        "try {",
        "  $target = $null",
        "  foreach ($e in $zip.Entries) {",
        "    $n = $e.FullName -replace '\\\\', '/'",
        "    if ($n.StartsWith('/') -or $n.Contains('..') -or $n.Contains(':')) { throw \"Unsafe zip entry: $n\" }",
        `    if (($n -replace '^\\./', '') -eq '${GATE_EXE}') { $target = $e }`,
        "  }",
        `  if ($null -eq $target) { throw 'Archive missing ${GATE_EXE}' }`,
        `  [System.IO.Compression.ZipFileExtensions]::ExtractToFile($target, '${extractedBin.replace(/'/g, "''")}', $true)`,
        "} finally { $zip.Dispose() }",
      ].join("; ");
      const ps = spawnSync(
        "powershell",
        ["-NoProfile", "-NonInteractive", "-Command", psScript],
        { stdio: "pipe", encoding: "utf8" },
      );
      if (ps.status !== 0) {
        throw new Error(`zip extraction failed: ${ps.stderr || ps.stdout}`);
      }
    }

    if (!existsSync(extractedBin) || !lstatSync(extractedBin).isFile()) {
      throw new Error(`Extracted archive did not contain regular file ${GATE_EXE}`);
    }

    const dest = cachedBinaryPath();
    atomicInstallBinary(extractedBin, dest);
    return dest;
  } finally {
    rmSync(tmpDir, { recursive: true, force: true });
  }
}

export async function resolveBinary() {
  const shared = await loadSharedResolver();
  if (shared && typeof shared.resolveNativeGateBinary === "function") {
    const found = shared.resolveNativeGateBinary({ selfPath: SELF_PATH });
    if (found) return found;
  } else {
    for (const envVar of ["AXIOM_GATE_BIN", "AXIOM_BIN"]) {
      const val = process.env[envVar]?.trim();
      if (val) {
        const resolved = path.resolve(val);
        return isExecutableFileFallback(resolved) ? resolved : val;
      }
    }
    if (process.env.AXIOM_GATE_DEV_WORKSPACE?.trim() === "1") {
      const ws = findInWorkspaceReleaseFallback([GATE_EXE, AXIOM_EXE]);
      if (ws) return ws;
    }
    const cached = cachedBinaryPath();
    if (isExecutableFileFallback(cached) && !isScriptShimFallback(cached)) {
      return cached;
    }
    for (const exeName of [GATE_EXE, AXIOM_EXE]) {
      const onPath = findNativeOnPathFallback(exeName);
      if (onPath) return onPath;
    }
  }

  if (process.env.AXIOM_GATE_AUTO_DOWNLOAD !== "0") {
    return await downloadVerifiedBinary();
  }

  throw new Error(
    "Could not locate native 'axiom-gate' binary. Set AXIOM_GATE_BIN, install to ~/.axiom-gate/bin, or set AXIOM_GATE_DEV_WORKSPACE=1 inside a local source checkout.",
  );
}

function isLegacyAxiomUmbrella(binPath) {
  const stem = path.parse(binPath).name.toLowerCase();
  return stem === "axiom";
}

async function main() {
  const bin = await resolveBinary();
  const rawArgs = process.argv.slice(2);
  const first = rawArgs[0];
  const needsGatePrefix =
    isLegacyAxiomUmbrella(bin) &&
    first !== undefined &&
    first !== "gate" &&
    !first.startsWith("-");
  const finalArgs = needsGatePrefix ? ["gate", ...rawArgs] : rawArgs;

  const child = spawn(bin, finalArgs, {
    stdio: "inherit",
    env: process.env,
    windowsHide: false,
  });

  child.on("error", (err) => {
    console.error(`[axiom-gate] Failed spawning '${bin}': ${err.message}`);
    process.exit(1);
  });

  child.on("exit", (code, signal) => {
    if (signal) {
      process.kill(process.pid, signal);
      return;
    }
    process.exit(code ?? 1);
  });
}

const isDirectExecution =
  process.argv[1] !== undefined && realpathSafe(process.argv[1]) === SELF_PATH;

if (isDirectExecution) {
  main().catch((err) => {
    console.error(`[axiom-gate] ${err instanceof Error ? err.message : String(err)}`);
    process.exit(1);
  });
}
