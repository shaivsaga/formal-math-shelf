# Verification receipt

- Scope is `new-bound`.
- Lean `v4.34.1`, Formal Conjectures pin `cf95275ab9c511809aadb90ee53855a2c9054188`, and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- The declarations use only `propext`, `Classical.choice`, and `Quot.sound`.
- The recorded `pp.all` SHA-256 and declaration list are in [attestation.json](attestation.json).

## Replay

From the shelf root after dependency setup, run:

```sh
sha256sum -c SHA256SUMS.txt
python3 replay.py ../formal-conjectures-replay monomial-cayley-graphs
```

The replay command uses Lean `v4.34.1` and the pinned dependency checkout. [Prior art and credit](../../lean-credit.md)
