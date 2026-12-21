# Bollobás–Meir Bounds — Verification Receipt (v0.7.0)

- **Lean toolchain:** `leanprover/lean4:v4.34.1`
- **Pinned Formal Conjectures:** `cf95275ab9c511809aadb90ee53855a2c9054188`
- **Target file:** `FormalConjectures/Arxiv/2603.22010/BollobasMeir.lean`
- **Upstream SHA-256:** `329ccae98725a03026ad4fcc55f61a6a1cad892e3fa9d57a3feea64aee927788`
- **Grader flags:** `--anti-gaming --reference-mode standalone` (grader `972f09c`)
- **Axioms:** strictly `[propext, Classical.choice, Quot.sound]` (`certificate` lemmas use `[propext]` only)
- **Forbidden constructs:** `0` (`sorry`, `admit`, `native_decide`, `Lean.ofReduceBool`, `bv_decide`, `unsafe`, `implemented_by`, `extern`)

## Per-Bundle Verification

| Bundle | Target | Exact Bound | Grader | `leanchecker` | Source SHA-256 | OLEAN SHA-256 |
|---|---|---:|---|---|---|---|
| `n4` | `bollobas_meir_three_of_card_le_four` | `2^(7/2)` (`n ≤ 4`) | PASS (exit 0) | PASS (exit 0) | see `receipts/grade_n4.json` | see `receipts/grade_n4.json` |
| `n5` | `bollobas_meir_three_of_card_le_five` | `2^(7/2)` (`n ≤ 5`) | PASS (exit 0, `109.61s`) | PASS (exit 0, `91.58s`) | see `receipts/grade_n5.json` | see `receipts/grade_n5.json` |
| `3d_v20` | `bollobas_meir_three_bound_16_937` | `169369519/10000000` | PASS (exit 0, `51.355s`) | PASS (exit 0, `25.355s`) | `d55e42cbdf743f63d5ccbc5c23365fe17258dbc8521b9bfd819b2a45ed7148e2` | `ce2a123f0aa1719ed2e561712928fca699582ea162d2d47301b9f419003a0c7c` |
| `4d_v20` | `bollobas_meir_four_bound_75_946` | `1518924509/20000000` | PASS (exit 0, `34.545s`) | PASS (exit 0, `15.362s`) | `b79d61c84d8d1580ec6807fc02a91c946c4ce8d38adbfe857946d5626c618aca` | `c37b6f67c071229291d0b058c59a33be9227eac9af781015d5124f6a6ac4e229` |
| `5d_v20` | `bollobas_meir_five_bound_330_394` | `33039360303/100000000` | PASS (exit 0, `43.547s`) | PASS (exit 0, `17.670s`) | `d11bd48b8cdcb992862af39ecb8ed17e51a139b72d8e16cc693bc7eb545c177a` | `20677c612714e9953fdb003e8bcf27299bd47c9514411b5c457e702991a3df14` |
| `6d_v20` | `bollobas_meir_six_bound_2560` | `2560` | PASS (exit 0, `137.253s`) | PASS (exit 0, `60.502s`) | `3c3139aa41bfff0e0a7f3f7b09b035fd564b9fad09242e2bccb21b3e4c04990b` | `6ec976d5ecb71aab83f26cbc728949d76777a62b5362392a1848ceaad8e4700e` |

All six bundles passed byte-for-byte regeneration in scratch prior to staging. See `receipts/` for full JSON audit artifacts (local absolute paths scrubbed).
