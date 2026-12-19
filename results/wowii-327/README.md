# WOWII 327

**exact-minimum**. The formalized witness has order 12, and `IsLeast` proves that 12 is the exact minimum counterexample order.

The result credits the known 12-vertex UHD witness. Claims beyond the stated graph property and minimum are not made. [Prior art and credit](../../lean-credit.md)

The result is machine-checked with Lean `v4.34.1` at Formal Conjectures pin `cf95275ab9c511809aadb90ee53855a2c9054188`, using only `propext`, `Classical.choice`, and `Quot.sound`. From the shelf root, replay it with:

```sh
python3 replay.py ../formal-conjectures-replay wowii-327
```

Verified declarations include WrittenOnTheWallII.GraphConjecture327.conjecture327 and `least_counterexample_order`. [Verification receipt](RECEIPT.md)
