# Erdős 256 — distinct exponents

**new-bound**. For strictly increasing exponents, the staged theorem gives `log f*(n) = O(√(n log n))` and a finite construction with exponents in `[1, 2n]`, removing the `log log n` factor from the Bourgain–Chang distinct-exponent comparison.

Bourgain–Chang’s named bound concerns the distinct-exponent variant. The original repeated-exponent question and unrestricted literature priority remain open. [Prior art and credit](../../lean-credit.md)

The result is machine-checked with Lean `v4.34.1` at Formal Conjectures pin `cf95275ab9c511809aadb90ee53855a2c9054188`, using only `propext`, `Classical.choice`, and `Quot.sound`. From the shelf root, replay it with:

```sh
python3 replay.py ../formal-conjectures-replay erdos-256
```

Verified declarations include Erdos256.erdos_256.variants.bourgain_chang, `Erdos256.exists_strict_exponents`, and `Erdos256.log_fStar_isBigO_sqrt`. [Verification receipt](RECEIPT.md)
