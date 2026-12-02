/// <reference types="vite/client" />

interface ImportMetaEnv {
  readonly VITE_WHOP_CHECKOUT_PRO_ALL?: string;
  readonly VITE_WHOP_CHECKOUT_PRO_QUANT?: string;
  readonly VITE_WHOP_CHECKOUT_PRO_GITHUB?: string;
  readonly VITE_WHOP_CHECKOUT_PRO_CSV?: string;
  readonly VITE_WHOP_CHECKOUT_TEAM_ORG?: string;
  readonly VITE_AXIOM_GATE_LICENSE_PUBKEY?: string;
}

interface ImportMeta {
  readonly env: ImportMetaEnv;
}
