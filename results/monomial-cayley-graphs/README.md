# Monomial Cayley graphs

**new-bound**. A unit generator of minimal-polynomial degree at most 17 has chromatic number at most 4.

Davidson, arXiv:2610.09474, Theorem 4.9 gives four colors through degree 8. The unrestricted Conjecture 4.7 and the 3-color conjecture remain open. [Prior art and credit](../../lean-credit.md)

The result is machine-checked with Lean `v4.34.1` at Formal Conjectures pin `cf95275ab9c511809aadb90ee53855a2c9054188`, using only `propext`, `Classical.choice`, and `Quot.sound`. From the shelf root, replay it with:

```sh
python3 replay.py ../formal-conjectures-replay monomial-cayley-graphs
```

Verified declarations include Arxiv.«2610.09474».chromaticNumber_le_four_of_natDegree_le_17 and the supporting declarations listed in the receipt. [Verification receipt](RECEIPT.md)
