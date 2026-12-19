# WOWII 181

**record-improvement**. A connected 12-vertex counterexample is formalized, with exact internal values supplied by `Exact.lean`. The statement makes the cardinality 12 explicit.

The known UHD comparison is a 21-vertex witness. No minimality claim is made here. [Prior art and credit](../../lean-credit.md)

The result is machine-checked with Lean `v4.34.1` at Formal Conjectures pin `cf95275ab9c511809aadb90ee53855a2c9054188`, using only `propext`, `Classical.choice`, and `Quot.sound`. From the shelf root, replay it with:

```sh
python3 replay.py ../formal-conjectures-replay wowii-181
```

Verified declarations include WrittenOnTheWallII.GraphConjecture181.conjecture181, `conjecture181_order12`, and `Twelve.exact_values`. [Verification receipt](RECEIPT.md)
