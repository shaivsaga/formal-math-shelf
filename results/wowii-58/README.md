# WOWII 58

There is a connected counterexample on every order `N ≥ 26` to the proposed inequality `⌈b(G)/l_avg(G)⌉ ≤ f(G)`, where `b(G)` is the largest induced bipartite order, `l_avg(G)` is the mean neighborhood independence number, and `f(G)` is the largest induced forest order.

Join a four-cycle to a clique of order `N − 4` by connecting one clique vertex to two adjacent cycle vertices. The first five neighborhood independence numbers are 2 and the rest are 1. Six vertices induce a bipartite graph. An induced forest uses at most three cycle vertices and two clique vertices. Hence `b(G)/l_avg(G) ≥ 6N/(N + 5) > 5 ≥ f(G)` when `N ≥ 26`.

The family adds orders 26–30 to the earlier family starting at 31. The minimum possible counterexample order remains undetermined here. [Prior art](../../lean-credit.md)

From the shelf root after [dependency setup](../../README.md#replay), run:

```sh
python3 replay.py ../formal-conjectures-replay wowii-58
```

[Verification receipt](RECEIPT.md)
