# WOWII 103

**exact-minimum**. `IsLeast` proves an exact minimum counterexample order of 11, and the theorem covers all connected nontrivial graphs when the gap is at least 2.

The result credits the known 11-vertex UHD witness. No broader classification is claimed. [Prior art and credit](../../lean-credit.md)

The result is machine-checked with Lean `v4.34.1` at Formal Conjectures pin `cf95275ab9c511809aadb90ee53855a2c9054188`, using only `propext`, `Classical.choice`, and `Quot.sound`. From the shelf root, replay it with:

```sh
python3 replay.py ../formal-conjectures-replay wowii-103
```

Verified declarations include WrittenOnTheWallII.GraphConjecture103.conjecture103, `least_counterexample_order`, and `inequality_of_small_order_or_large_gap`. [Verification receipt](RECEIPT.md)
