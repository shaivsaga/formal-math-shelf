# Factorial separation

**new-bound**. For every `n ≥ 8`, `m ≥ 2`, and `k ≥ 2` with `256 ∣ k`, the factorial gap is greater than `n²` after multiplication by 9.

This covers a quadratic gap in the stated divisibility family. General separation remains open. Credit is due to Valmir Krasniqi, Kevin Buehler, and TheMathTurtle for the related problem and finite or general comparisons. [Prior art and credit](../../lean-credit.md)

The result is machine-checked with Lean `v4.34.1` at Formal Conjectures pin `cf95275ab9c511809aadb90ee53855a2c9054188`, using only `propext`, `Classical.choice`, and `Quot.sound`. From the shelf root, replay it with:

```sh
python3 replay.py ../formal-conjectures-replay factorial-separation
```

Verified declarations include Arxiv.«2610.25661».quadratic_gap_256_dvd and `quadratic_gap_five_dvd`. [Verification receipt](RECEIPT.md)
