# Chung's coprime central band

Let `r > 0` be a multiple of six, let `n = 2^r + 2`, and let `G = gcdCoprimeBand(n)` be the GCD of the central-band binomial coefficients `C(n,k)` with `gcd(n,k) = 1` and `b(n) < k < n − b(n)`, where `b(n)` is `n` minus the largest prime power at most `n`. Then `G = 4n · 3^t` for some `0 ≤ t ≤ v₃(r)`. The proof also gives `G = 4n` for every such `r ≤ 2 · 3^44`.

Valuation bounds isolate 3 as the only possible extra prime factor. Lucas's theorem reduces equality to finding an admissible index whose ternary digits satisfy a digitwise bound. Modular periodicity prunes residue classes and the Lean proof checks the remaining representatives in the bounded range.

Chung's equality for all positive multiples of six remains open. [Prior art](../../lean-credit.md)

From the shelf root after [dependency setup](../../README.md#replay), run:

```sh
python3 replay.py ../formal-conjectures-replay chung-central-binomial-gcd
```

[Verification receipt](RECEIPT.md)
