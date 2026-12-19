#!/usr/bin/env python3
"""Construct both witnesses and cross-check the small sets by exhaustive enumeration."""

from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import sys


def check(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def graph6(adj):
    # For orders below 63 the header is a single character.
    bits = "".join(str(int(i in adj[j])) for j in range(len(adj)) for i in range(j))
    bits += "0" * (-len(bits) % 6)
    return chr(63 + len(adj)) + "".join(
        chr(63 + int(bits[i:i+6], 2)) for i in range(0, len(bits), 6))


def build(short):
    words = list(product((0, 1), repeat=3))
    labels = [slot for slot in product(range(3), (0, 1), range(4))
              if not (short and slot == (2, 1, 3))]
    n = len(words) + len(labels)
    vertices = set(range(n))
    adj = [set() for _ in vertices]

    def edge(u, v):
        adj[u].add(v)
        adj[v].add(u)

    for u, (axis, bit, _) in enumerate(labels, start=8):
        for v, word in enumerate(words):
            if word[axis] != bit:
                edge(u, v)
        for v in range(8, u):
            if labels[v - 8][0] == axis:
                edge(u, v)
    if short:
        edge(0, 6)
        edge(2, 4)

    check(all(i not in adj[i] and all(i in adj[j] for j in adj[i]) for i in vertices),
          "simple undirected graph")
    reached = {0}
    while (more := set.union(reached, *(adj[i] for i in reached))) != reached:
        reached = more
    check(reached == vertices, "connected")
    degrees = [len(neighbors) for neighbors in adj]
    layer = {i for i in vertices if degrees[i] == max(degrees)}
    inside = [(i, j) for i, j in combinations(sorted(layer), 2) if i in adj[j]]
    outside = sorted(vertices - layer)
    check(max(degrees) == 12 and layer == set(range(8)), "maximum-degree layer")
    check(len(inside) == (2 if short else 0), "number of edges in the maximum layer")

    def independent(t):
        return all(i not in adj[j] for i, j in combinations(t, 2))

    def dominates(t):
        return set.union(set(t), *(adj[i] for i in t)) == vertices

    sample = [8 + labels.index((i, 0, 0)) for i in range(3)]
    check(independent(sample) and set(sample) <= set(outside), "independent triple outside")
    check(not any(map(independent, combinations(outside, 4))), "no independent four outside")
    check(independent([0] + sample) and dominates([0] + sample), "independent dominating four")
    counts = []
    for k in range(5):
        counts.append(sum(1 for t in combinations(range(n), k) if independent(t) and dominates(t)))
    check(counts[:4] == [0] * 4 and counts[4] > 0, "minimum independent domination number")
    check(3 + 2 * (len(inside) // 3) < 4, "strict violation")

    return dict(order=n, size=sum(degrees) // 2, connected=True,
                graph6=graph6(adj), degree_multiplicities=dict(Counter(degrees)),
                maximum_degree_vertices=sorted(layer), internal_edges=inside,
                independence_number_outside=3, independent_triple_outside=sample,
                independent_domination_number=4, independent_dominating_four=[0] + sample,
                independent_dominating_counts_by_size_0_to_4=counts,
                proposed_bound=3 + 2 * (len(inside) // 3),
                words_numbered_from_0=words, labels_numbered_from_8=labels)


if __name__ == "__main__":
    graphs = [build(short) for short in (True, False)]
    output = Path(__file__).resolve().parent / "witnesses.json"
    if sys.argv[1:] == ["--check"]:
        check(json.loads(output.read_text()) == json.loads(json.dumps(graphs)), "stored graph data")
    elif not sys.argv[1:]:
        output.write_text(json.dumps(graphs, indent=2) + "\n")
    else:
        raise SystemExit("usage: witnesses.py [--check]")
    for g in graphs:
        print(f"PASS n={g['order']}, edges={g['size']}, "
              f"degree multiplicities={g['degree_multiplicities']}, "
              f"inside={g['internal_edges']}, i=4 > 3, "
              f"counts={g['independent_dominating_counts_by_size_0_to_4']}")
