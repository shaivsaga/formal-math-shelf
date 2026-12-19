# WOWII 422a

The proposed upper bound on the independent domination number uses the independence number outside the maximum-degree layer `M`, plus twice the floor of the number of edges inside `M` divided by three. There are connected counterexamples at orders 31 and 32. Both have independent domination number 4 and proposed bound 3.

Build the 32-vertex graph from eight binary words of length three and three cliques of eight labels each. Join words to labels whose bit disagrees at the corresponding coordinate. For order 31, delete a label and add two edges between words to restore the maximum-degree layer. The three disjoint cliques outside `M` give independence number 3. Counting the domination requirements around a chosen word rules out independent dominating sets of size three, and the all-zero word with three zero labels gives a set of size four.

Akmal Bakhodirov previously gave a 63-vertex counterexample. The minimum possible counterexample order remains undetermined here. [Prior art](../../lean-credit.md)

From the shelf root after [dependency setup](../../README.md#replay), run:

```sh
python3 replay.py ../formal-conjectures-replay wowii-422a
python3 results/wowii-422a/witnesses.py --check
```

The witness check enumerates vertex sets of size at most four for the graph encodings in [witnesses.json](witnesses.json). [Verification receipt](RECEIPT.md)
