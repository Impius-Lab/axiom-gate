#!/usr/bin/env node
import { spawn, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import {
  accessSync,
  chmodSync,
  constants as fsConstants,
  copyFileSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  realpathSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const SELF_PATH = realpathSafe(fileURLToPath(import.meta.url));
const IS_WIN = process.platform === "win32";
const GATE_EXE = IS_WIN ? "axiom-gate.exe" : "axiom-gate";
const AXIOM_EXE = IS_WIN ? "axiom.exe" : "axiom";

function realpathSafe(p) {
  try {
    return realpathSync(p);
  } catch {
    return path.resolve(p);
  }
}

function isExecutableFile(filePath) {
  if (!existsSync(filePath)) {
    return false;
  }
  try {
    accessSync(filePath, IS_WIN ? fsConstants.F_OK : fsConstants.X_OK);
    return true;
  } catch {
    return false;
  }
}

function isScriptShim(filePath) {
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
    const head = readFileSync(filePath).subarray(0, 64).toString("utf8");
    if (head.startsWith("#!") && (head.includes("node") || head.includes("python"))) {
      return true;
    }
  } catch {
    return false;
  }
  return false;
}

function findNativeOnPath(exeName) {
  const rawPath = process.env.PATH ?? "";
  for (const dir of rawPath.split(path.delimiter)) {
    if (!dir) continue;
    const candidate = path.join(dir, exeName);
    if (!isExecutableFile(candidate)) continue;
    if (realpathSafe(candidate) === SELF_PATH) continue;
    if (isScriptShim(candidate)) continue;
    return candidate;
  }
  return null;
}

function findInWorkspaceRelease(exeName) {
  const starts = [process.cwd(), path.dirname(SELF_PATH)];
  const visited = new Set();
  for (const start of starts) {
    let cur = path.resolve(start);
    while (true) {
      if (!visited.has(cur)) {
        visited.add(cur);
        const candidate = path.join(cur, "target", "release", exeName);
        if (isExecutableFile(candidate)) {
          return candidate;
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

async function downloadVerifiedBinary() {
  const spec = platformArchiveName();
  if (!spec) {
    throw new Error(
      `No prebuilt axiom-gate binary for ${process.platform}/${process.arch}. Build from source: cargo build --release -p axiom-gate-cli`,
    );
  }

  const repo = process.env.AXIOM_GATE_REPO?.trim() || "Impius-Lab/axiom-gate";
  const version = process.env.AXIOM_GATE_VERSION?.trim() || "latest";
  const baseUrl =
    version === "latest"
      ? `https://github.com/${repo}/releases/latest/download`
      : `https://github.com/${repo}/releases/download/${version}`;

  const tmpDir = mkdtempSync(path.join(os.tmpdir(), "axiom-gate-dl-"));
  try {
    const sumsRes = await fetch(`${baseUrl}/SHA256SUMS.txt`, { redirect: "follow" });
    if (!sumsRes.ok) {
      throw new Error(`Failed downloading SHA256SUMS.txt (HTTP ${sumsRes.status})`);
    }
    const sumsText = await sumsRes.text();
    let expectedSha = null;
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

    const binRes = await fetch(`${baseUrl}/${spec.archive}`, { redirect: "follow" });
    if (!binRes.ok) {
      throw new Error(`Failed downloading ${spec.archive} (HTTP ${binRes.status})`);
    }
    const buf = Buffer.from(await binRes.arrayBuffer());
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

    if (spec.format === "tar.gz") {
      const tar = spawnSync("tar", ["-xzf", archivePath, "-C", extractDir], {
        stdio: "pipe",
        encoding: "utf8",
      });
      if (tar.status !== 0) {
        throw new Error(`tar extraction failed: ${tar.stderr || tar.stdout}`);
      }
    } else {
      const ps = spawnSync(
        "powershell",
        [
          "-NoProfile",
          "-NonInteractive",
          "-Command",
          `Expand-Archive -LiteralPath '${archivePath.replace(/'/g, "''")}' -DestinationPath '${extractDir.replace(/'/g, "''")}' -Force`,
        ],
        { stdio: "pipe", encoding: "utf8" },
      );
      if (ps.status !== 0) {
        throw new Error(`zip extraction failed: ${ps.stderr || ps.stdout}`);
      }
    }

    const extractedBin = path.join(extractDir, GATE_EXE);
    if (!existsSync(extractedBin)) {
      throw new Error(`Extracted archive did not contain ${GATE_EXE}`);
    }

    const dest = cachedBinaryPath();
    mkdirSync(path.dirname(dest), { recursive: true });
    copyFileSync(extractedBin, dest);
    if (!IS_WIN) {
      chmodSync(dest, 0o755);
    }
    return dest;
  } finally {
    rmSync(tmpDir, { recursive: true, force: true });
  }
}

async function resolveBinary() {
  const envGate = process.env.AXIOM_GATE_BIN?.trim();
  if (envGate) {
    const resolved = path.resolve(envGate);
    return existsSync(resolved) ? resolved : envGate;
  }

  const wsGate = findInWorkspaceRelease(GATE_EXE);
  if (wsGate) return wsGate;

  const pathGate = findNativeOnPath(GATE_EXE);
  if (pathGate) return pathGate;

  const envAxiom = process.env.AXIOM_BIN?.trim();
  if (envAxiom) {
    const resolved = path.resolve(envAxiom);
    return existsSync(resolved) ? resolved : envAxiom;
  }

  const wsAxiom = findInWorkspaceRelease(AXIOM_EXE);
  if (wsAxiom) return wsAxiom;

  const pathAxiom = findNativeOnPath(AXIOM_EXE);
  if (pathAxiom) return pathAxiom;

  const cached = cachedBinaryPath();
  if (isExecutableFile(cached)) return cached;

  if (process.env.AXIOM_GATE_AUTO_DOWNLOAD !== "0") {
    return await downloadVerifiedBinary();
  }

  throw new Error(
    "Could not locate native 'axiom-gate' binary. Set AXIOM_GATE_BIN or install via https://axiom-gate-site.weight-space-engineering.workers.dev.",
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

main().catch((err) => {
  console.error(`[axiom-gate] ${err instanceof Error ? err.message : String(err)}`);
  process.exit(1);
});
