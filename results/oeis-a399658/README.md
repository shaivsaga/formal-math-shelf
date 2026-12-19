# OEIS A399658

Let `a(n)` denote the `n`th return time to zero for the walk that moves toward zero by a jump whose length is the number of visits so far to the current position. From zero the walk jumps right. For `2n + 1 = p^e`, `p` prime and `e ≥ 1`, if 2 has full multiplicative order modulo `p^e`, then

`a(n) = n(n + 1) − (p^(e − 1) − 1)`.

Counting incoming jumps by depth bounds the return by a reduced budget obtained by trimming the last jump at each label divisible by `p`. In the prime-power case under the order hypothesis, iterating the last-exit map reaches zero and forces the budget to be attained. The source also proves unconditional families for powers of 3 and 5.

Ferudun's OEIS notes already cover existence, the prime-divisor upper bound, and exponent one. The contribution concerns exponents `e ≥ 2` under the stated order hypothesis. The general lower bound remains open. [Prior art](../../lean-credit.md)

From the shelf root after [dependency setup](../../README.md#replay), run:

```sh
python3 replay.py ../formal-conjectures-replay oeis-a399658
```

[Verification receipt](RECEIPT.md)
