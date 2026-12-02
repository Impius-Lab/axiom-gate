import { existsSync, readFileSync } from "node:fs";
import { resolve } from "node:path";
import { describe, expect, it } from "vitest";
import { WORKSPACE_TOOL_TEMPLATES } from "../data/workspaceTools";

const STUDIO_ROOT = resolve(import.meta.dirname, "..", "..");
const WORKSPACE_ROOT = resolve(STUDIO_ROOT, "..", "..", "..", "..");

describe("Swiss Cryptographic Ledger UI guardrails & zero missing assets", () => {
  const css = readFileSync(resolve(STUDIO_ROOT, "src/styles/studio.css"), "utf-8");
  const mainTsx = readFileSync(resolve(STUDIO_ROOT, "src/main.tsx"), "utf-8");
  const indexHtml = readFileSync(resolve(STUDIO_ROOT, "index.html"), "utf-8");

  it("enforces Swiss Ledger palette and forbids dark-SaaS glassmorphism slop", () => {
    for (const token of [
      "#F6F3EC",
      "#EDE8DC",
      "#17191A",
      "#4A4F52",
      "#C9B99A",
      "#14634A",
      "#B83227",
      "#B46912",
    ]) {
      expect(css.toUpperCase()).toContain(token);
    }

    expect(css.toLowerCase()).not.toContain("backdrop-filter");
    expect(css.toLowerCase()).not.toContain("#0a1019");
    expect(css).toContain("flex-wrap: wrap");
    expect(css).not.toMatch(/@keyframes[\s\S]*transform:/i);
  });

  it("bundles local @fontsource fonts with zero external font CDNs", () => {
    expect(indexHtml).not.toMatch(/fonts\.googleapis\.com|fonts\.gstatic\.com/i);
    expect(css).not.toMatch(/fonts\.googleapis\.com|fonts\.gstatic\.com/i);

    const fontImports = [...mainTsx.matchAll(/import\s+"(@fontsource\/[^"]+)";/g)].map(
      (m) => m[1],
    );
    expect(fontImports.length).toBeGreaterThanOrEqual(9);
    for (const spec of fontImports) {
      const fullPath = resolve(STUDIO_ROOT, "node_modules", spec);
      expect(existsSync(fullPath), `Missing font asset: ${spec}`).toBe(true);
    }
  });

  it("matches all 7 workspace .axiom tool templates to existing source files", () => {
    expect(WORKSPACE_TOOL_TEMPLATES).toHaveLength(7);
    for (const tpl of WORKSPACE_TOOL_TEMPLATES) {
      const fullPath = resolve(WORKSPACE_ROOT, tpl.tool_path);
      expect(existsSync(fullPath), `Missing tool file: ${tpl.tool_path}`).toBe(true);
    }
  });
});
