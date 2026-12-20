# Credits & Prior Art

- **Problem statement & partition conjectures:** József Balogh, Felix Christian Clemen, and Bernard Lidický.
- **Previous upper bound (`0.074 n²`):** Xu and Zhang (also disproved the original `n²/16` conjecture).
- **Published flag-algebra upper bound (`0.0671 n² + 5 n^(5/3)`) & `425/6498` extremal five-wheel construction:** Ignacy Buczek, Andrzej Grzesik, and Kuc, *Seeking the dense half in $K_4$-free graphs*, `arXiv:2611.07082v1` (November 2026). Bernard Lidický's flag-algebra program was modified and extended by Ignacy Buczek for that work.
- **Formal conjecture benchmark statement:** `google-deepmind/formal-conjectures` (`FormalConjectures/Arxiv/2611.07082/DenseHalfK4Free.lean`, pinned at commit `cf95275ab9c511809aadb90ee53855a2c9054188`, Lean `v4.34.1`, Apache-2.0).
- **Triangle-free subcase note:** Prior community/OMA work addressed ingestion, reductions, and the triangle-free subcase.
- **This release (`v0.5.0`):** AI-assisted unconditional Lean `v4.34.1` closure strictly below `0.0671` (`C_cert < 671 / 10000`), composing the graph-to-scalar reduction (`GraphToScalar.lean`), the sparse 4-variable polynomial interpreter & contact-box bridge (`Poly4Sound.lean`), pure-kernel verification of all 471 certificate leaves (`ForestVerifier.lean`, independently replayed with `leanchecker`), and sharp rounding (`FractionalRounding.lean`), using only standard axioms `[propext, Classical.choice, Quot.sound]`.
