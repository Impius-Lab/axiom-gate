export function formatInt(value: number): string {
  return new Intl.NumberFormat("en-US").format(Math.trunc(value));
}

export function truncateHash(hash: string | null | undefined, head = 18, tail = 8): string {
  if (!hash) return "n/a";
  if (hash.length <= head + tail + 3) return hash;
  return `${hash.slice(0, head)}...${hash.slice(-tail)}`;
}

export function formatTimestamp(
  timestampMs?: number | null,
  timestampIso?: string | null,
): string {
  if (typeof timestampMs === "number" && Number.isFinite(timestampMs) && timestampMs > 0) {
    const d = new Date(timestampMs);
    if (!Number.isNaN(d.getTime())) {
      return d.toISOString().replace("T", " ").replace(/\.\d{3}Z$/, " UTC");
    }
  }
  if (timestampIso && timestampIso.trim().length > 0) {
    return timestampIso.replace("T", " ").replace("Z", " UTC");
  }
  return "n/a";
}

export function formatTierLabel(tier: string | null | undefined): string {
  const clean = (tier ?? "core").toLowerCase();
  if (clean === "core") return "CORE";
  if (clean === "pro_all") return "PRO ALL";
  if (clean === "pro_quant") return "PRO QUANT";
  if (clean === "pro_github") return "PRO GITHUB";
  if (clean === "pro_csv") return "PRO CSV";
  if (clean.startsWith("pro")) return clean.replace(/_/g, " ").toUpperCase();
  return clean.toUpperCase();
}

export function isProTier(tier: string | null | undefined): boolean {
  return (tier ?? "core").toLowerCase() !== "core";
}

export function formatRouteSpec(route: {
  method: string;
  scheme: string;
  host_port: string;
  path_prefix: string;
}): string {
  const prefix = route.path_prefix.startsWith("/")
    ? route.path_prefix
    : `/${route.path_prefix}`;
  return `${route.method.toUpperCase()} ${route.scheme.toLowerCase()}://${route.host_port}${prefix}`;
}

export async function copyToClipboard(text: string): Promise<boolean> {
  try {
    if (typeof navigator !== "undefined" && navigator.clipboard?.writeText) {
      await navigator.clipboard.writeText(text);
      return true;
    }
  } catch {
    // Fallback below
  }
  try {
    if (typeof document !== "undefined") {
      const ta = document.createElement("textarea");
      ta.value = text;
      ta.setAttribute("readonly", "true");
      ta.style.position = "fixed";
      ta.style.opacity = "0";
      document.body.appendChild(ta);
      ta.select();
      const ok = document.execCommand("copy");
      ta.remove();
      return ok;
    }
  } catch {
    return false;
  }
  return false;
}
