# Verification receipt · v0.6.0 · 2026-12-21

The source manifest passed 15/15 SHA-256 checks. The eight Lean files match both that manifest and the original grader inputs. The final audit records exit 0 for `grader.py --anti-gaming --reference-mode standalone` and independent `leanchecker` replay on all four bundles. Packaging checked the stored grades and object digests without rerunning either tool. No detached grade signatures accompanied the manifest. Replay objects are identified below and excluded from the release.

Formal Conjectures revision `cf95275ab9c511809aadb90ee53855a2c9054188` supplies the definitions. The upstream Ruzsa source SHA-256 is `1dfdc831399794fde0d3a48e8248910835479fb273343167da41e0cf068dba56`. Each grade records a matching reference and solution type. Its axiom report applies to the named target.

| Bundle | Standalone target under `Arxiv.«2606.11069»` |
| --- | --- |
| [ruzsa_exact_certs_72](lean/ruzsa_exact_certs_72/grade_r5_certs.json) | `ruzsa_exact_six_round5` |
| [ruzsa_cap_192](lean/ruzsa_cap_192/grade_r4_cap.json) | `ruzsa_cap_round4` |
| [ruzsa_gap_fifth](lean/ruzsa_gap_fifth/grade_r3.json) | `ruzsa_structural_bounds_round2` |
| [ruzsa_cap_144_finite](lean/ruzsa_cap_144_finite/grade_r10_cap.json) | `parity_corollary_cap144` |

The finite ladder theorem `ruzsaNumber_le_144_ladder` belongs to the replayed solution whose graded target is the conditional parity corollary. The exact challenge and solution agree on all 149 distinct modulus–cardinality pairs across 72 moduli, 48 with multiple cardinalities. The 17 beyond the published table are 101–112, 114–115, 117, 127 and 133.

Run `sha256sum -c SHA256SUMS.txt` from this directory for the public files. [Empirical summaries](empirical/README.md) report separate computations and include no raw tables.

## Scope and prior bounds

These unrefereed Lean `v4.34.1` results have single-kernel verification and independent `leanchecker` replay. The graded targets use only `propext`, `Classical.choice` and `Quot.sound`. Palomar triple-kernel verification is separate. C++20/`__int128` computations count only as empirical evidence.

The Lean bound of 192 matches Ding–Zhao (2024). The finite 144 theorem covers `m ≤ 100,000`. Ding–Sun–Zhao’s July 2026 preprint [arXiv:2607.06167](https://arxiv.org/abs/2607.06167) already proves **Rₘ ≤ 128 for every positive m**. Neither formalized upper bound is a new mathematical record.

All three asymptotic conjectures in `FormalConjectures/Arxiv/2606.11069/RuzsaNumbers.lean` remain **OPEN** — `extremalSets_different_card`, `extremalSets_largestGap_small` and `extremalSets_even_proportion`. In `SquareRootsOfUnityChains.lean`, `card_A_le_three` remains **OPEN**. No asymptotic conjecture is resolved here.

## SHA-256 provenance

Each grade follows the sequence **original → staged → public**. The first substitution anonymized local source paths. For publication, 15 working-directory arguments per grade became `<workdir>`. All other staged bytes are unchanged. The four `target.json` files came from the corresponding original bundles outside the staged manifest. Their target names, imports, definitions, reference mode and upstream source digest agree with the grading records and source receipt. They are byte-identical to those originals.

### ruzsa_exact_certs_72

- `grade_r5_certs.json` original → staged → public
  1. `dc49bc7fe2a1aa92a5d9c3b889b82ed4d3eaa795a81fc3f6af6d2d1f0d242082`
  2. `a9518ecb3c5a550d8faab842033babb271c96cb1b10df55af86882a10199f1a5`
  3. `a1979f818b54a4e3619874244bed4ee33ba802d3c166313c07b5ce3ff3f41776`
- `Solution.lean` — `58e311dfefe346a4b12c79aaf26ff7794421e62ab85c82aad6ef9a3166b6ef96`
- `Challenge.lean` — `93b5b19ba33c470bf330b4d1b7c3cf3147fef44b45a10ce9b4ef37b0a68b4e05`
- `target.json` — `a3bb90ec63cb08f1172a082cbafd991d45b3f3e9f5c28041fdaccd2ec51b75e5`
- Replay `Solution.olean` — `d5022ed76f61fe660fb1bf53a2d7e4c8d34a52edcb1929960aaa7fa9745938de`

### ruzsa_cap_192

- `grade_r4_cap.json` original → staged → public
  1. `be826b2258a3866a8b08a683acd5d5ba32c1631ae677354079a40223b6a10fdb`
  2. `8f991b073937f019da9789f2e9c663a25dc552b2dc5b5d62dc623f564bf51785`
  3. `c8f2e2df7516ab7e027b36d35f8b180bbbfdce3e2de65503b5958f6892d54511`
- `Solution.lean` — `76114818e0d71fbbd796a3299bd327396852c18bb79066d8d659c1513b74c183`
- `Challenge.lean` — `cf0d9c55ce2102beedc5903adee20b883e3febfb42abd6e12916b9d92f15c639`
- `target.json` — `546b1942eab4ddcb9119416bcc5e62b904f60c5a37b8abc4afdf075166ed26bb`
- Replay `Solution.olean` — `1039fdce1914130907949e89d05d5a8849d1404d75b706467dcb4f2efaea667f`

### ruzsa_gap_fifth

- `grade_r3.json` original → staged → public
  1. `8b5005c01c9ce3818641ec07cd2269fc19b0fc2066a7c45eac6617f3f66e9b7d`
  2. `13e9d98230d656f00bc8aaf141237b9fadd06bf11c57a406915bfb76a5c83a05`
  3. `980f74b127589e5955dce5b02bfb432b1c0f9c2d0ecc285e79653a29ee83f1f9`
- `Solution.lean` — `16323aa951c99d7a46903129677a06ddb8bd9a9659ac62ae6db8a6300324ea97`
- `Challenge.lean` — `1408300eb2fa5ecc058578d79462e3d14a7155231cbd52d0914f7baffd1d7e94`
- `target.json` — `ad7d1554b232354195e46e76b749ea58472412d8d9ed2b7042464d02ec63b997`
- Replay `Solution.olean` — `d0fc3d329058da4c892bb2e898867315669e54f4303cd8de0c024048ea210109`

### ruzsa_cap_144_finite

- `grade_r10_cap.json` original → staged → public
  1. `422a02e8b71330c721fc653da3d4522951dc30384100a10381d14623eab84587`
  2. `9b36dc59a847f72704fdf899697a2108ad48a02899c645b282e9ba5eddc935c1`
  3. `fb503943ff8eeea95e79611ffd4aa62dfaffdedc18992c179664f2339a5bd780`
- `Solution.lean` — `fb99ecaa7d61bc20e1bb4192fb6addbe0b93141204e61ef8ba73c8a04590c02e`
- `Challenge.lean` — `f8bcfe76ba08d4fa40dc873502f86546fff99a8cd206bfef0c8777bd6819b2c2`
- `target.json` — `d90bfe564096760cc88600b0a11e3c4f6310c6925941e4f6a8068c04f3c720bc`
- Replay `Solution.olean` — `17158892e97dee10861cb421177ab6213cd815923bc0c017f11caed973316712`
