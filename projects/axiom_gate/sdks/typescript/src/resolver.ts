import {
  accessSync,
  constants as fsConstants,
  existsSync,
  readFileSync,
  realpathSync,
  statSync,
} from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

export const IS_WIN = process.platform === "win32";
export const GATE_EXE = IS_WIN ? "axiom-gate.exe" : "axiom-gate";
export const AXIOM_EXE = IS_WIN ? "axiom.exe" : "axiom";

export function realpathSafe(p: string): string {
  try {
    return realpathSync(p);
  } catch {
    return path.resolve(p);
  }
}

export function isExecutableFile(filePath: string): boolean {
  if (!existsSync(filePath)) {
    return false;
  }
  try {
    if (!statSync(filePath).isFile()) {
      return false;
    }
    accessSync(filePath, IS_WIN ? fsConstants.F_OK : fsConstants.X_OK);
    return true;
  } catch {
    return false;
  }
}

export function isScriptShim(filePath: string): boolean {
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

export function findNativeOnPath(
  exeName: string,
  options: { pathEnv?: string; selfPath?: string } = {},
): string | null {
  const rawPath = options.pathEnv ?? process.env.PATH ?? "";
  const selfResolved = options.selfPath ? realpathSafe(options.selfPath) : null;
  for (const dir of rawPath.split(path.delimiter)) {
    if (!dir) continue;
    const candidate = path.join(dir, exeName);
    if (!isExecutableFile(candidate)) continue;
    const resolved = realpathSafe(candidate);
    if (selfResolved && resolved === selfResolved) continue;
    if (isScriptShim(resolved)) continue;
    return resolved;
  }
  return null;
}

export function cachedBinaryPath(homeDir: string = os.homedir()): string {
  return path.join(homeDir, ".axiom-gate", "bin", GATE_EXE);
}

function findInWorkspaceRelease(exeNames: readonly string[], searchFrom?: string): string | null {
  const moduleDir = path.dirname(fileURLToPath(import.meta.url));
  const roots = [
    searchFrom ? path.resolve(searchFrom) : undefined,
    process.cwd(),
    moduleDir,
  ].filter((x): x is string => Boolean(x));

  const visited = new Set<string>();
  for (const start of roots) {
    let cur = start;
    while (true) {
      if (!visited.has(cur)) {
        visited.add(cur);
        for (const exeName of exeNames) {
          const candidate = path.join(cur, "target", "release", exeName);
          if (isExecutableFile(candidate) && !isScriptShim(candidate)) {
            return candidate;
          }
        }
      }
      const parent = path.dirname(cur);
      if (parent === cur) {
        break;
      }
      cur = parent;
    }
  }
  return null;
}

function resolveExplicitCandidate(raw: string, selfPath?: string): string {
  const trimmed = raw.trim();
  const resolved = path.resolve(trimmed);
  if (isExecutableFile(resolved)) {
    return resolved;
  }
  if (!trimmed.includes(path.sep) && !trimmed.includes("/")) {
    const exeName = IS_WIN && !trimmed.toLowerCase().endsWith(".exe") ? `${trimmed}.exe` : trimmed;
    const onPath = findNativeOnPath(exeName, { selfPath });
    if (onPath) {
      return onPath;
    }
  }
  return trimmed;
}

export interface ResolveBinaryOptions {
  axiomBin?: string;
  searchFrom?: string;
  selfPath?: string;
  homeDir?: string;
  pathEnv?: string;
  env?: NodeJS.ProcessEnv;
}

/**
 * Resolves the native `axiom-gate` (preferred) or `axiom` executable using a trusted order
 * that blocks untrusted CWD/ancestor binary hijacking and skips npm/Python/shell shims:
 *   1. Explicit `axiomBin` argument
 *   2. `AXIOM_GATE_BIN` (or `AXIOM_BIN`) environment variable
 *   3. Workspace `target/release/{axiom-gate,axiom}` ONLY when `AXIOM_GATE_DEV_WORKSPACE=1`
 *   4. `~/.axiom-gate/bin/axiom-gate(.exe)`
 *   5. Native `axiom-gate(.exe)` / `axiom(.exe)` on `PATH` (skipping shims)
 */
export function resolveNativeGateBinary(options: ResolveBinaryOptions = {}): string | null {
  const env = options.env ?? process.env;
  const selfPath = options.selfPath;

  if (options.axiomBin && options.axiomBin.trim().length > 0) {
    return resolveExplicitCandidate(options.axiomBin, selfPath);
  }

  for (const envVar of ["AXIOM_GATE_BIN", "AXIOM_BIN"] as const) {
    const val = env[envVar]?.trim();
    if (val) {
      return resolveExplicitCandidate(val, selfPath);
    }
  }

  if (env.AXIOM_GATE_DEV_WORKSPACE?.trim() === "1") {
    const ws = findInWorkspaceRelease([GATE_EXE, AXIOM_EXE], options.searchFrom);
    if (ws) {
      return ws;
    }
  }

  const cached = cachedBinaryPath(options.homeDir);
  if (isExecutableFile(cached) && !isScriptShim(cached)) {
    return cached;
  }

  for (const exeName of [GATE_EXE, AXIOM_EXE] as const) {
    const onPath = findNativeOnPath(exeName, { pathEnv: options.pathEnv ?? env.PATH, selfPath });
    if (onPath) {
      return onPath;
    }
  }

  return null;
}

/**
 * Resolves the native `axiom-gate` (preferred) or `axiom` binary path deterministically
 * without untrusted CWD/ancestor hijacking or shim recursion.
 */
export function resolveAxiomBinary(axiomBin?: string, searchFrom?: string): string {
  return resolveNativeGateBinary({ axiomBin, searchFrom }) ?? GATE_EXE;
}
