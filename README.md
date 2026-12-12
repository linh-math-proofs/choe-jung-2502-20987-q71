# Uniqueness of the Odd-Cycle Obstruction for Higher Secant Complexes

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.24877992](https://doi.org/10.5281/zenodo.24877992)  
**Source Problem:** [arXiv:2502.20987](https://arxiv.org/abs/2502.20987)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

Question 7.1 of Choe and Jung (A Fröberg type theorem for higher secant complexes, arXiv:2502.20987) asks whether for every integer q ≥ 3, every F_{q,1}-, F_{q,2}-, and C_{2q+3}-free finite simple graph is necessarily F_{q+1,1}-free. We answer this question affirmatively by proving a sharper classification valid for all q ≥ 1: among F_{q,1}- and F_{q,2}-free finite simple graphs, the odd cycle C_{2q+3} is the unique member of F_{q+1,1}. Consequently, the lower-secant assumption in Corollary 1.4 of Choe and Jung can be removed unconditionally, so property N_{q+1,p} of S(σ_q Δ) always implies property N_{q+2,p-2} of S(σ_{q+1} Δ) for all q ≥ 1 and p ≥ 3. Our proof is completely elementary and avoids the Strong Perfect Graph Theorem: gallery connectivity from F_{q,2}-freeness locks proper (q+1)-colorings of vertex-deleted complements, forcing |V(G)| = 2q+3, factor-critical connectedness, and a deterministic degree-2 cycle walk yielding G ≅ C_{2q+3}.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 5 Lean modules (2,586 lines total), including the 166-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (166 lines, SHA-256 `62f3310a0134832e…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `ChoeJung2502.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `ChoeJung2502.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `ChoeJung2502.IsClique` | Clique C ⊆ V in G (pairwise adjacent vertices) |
| `ChoeJung2502.IsIndepSet` | Independent set I ⊆ V in G (pairwise non-adjacent vertices) |
| `ChoeJung2502.IsCliqueCoverable` | q-clique-coverability of W ⊆ V in G (equivalently proper q-colorability of the complement of G[W]) |
| `ChoeJung2502.InducesFq1` | Induced subgraph G[W] belongs to F_{q,1} (not K̄_{q+1}, not q-clique-coverable, every proper subset q-clique-coverable) |
| `ChoeJung2502.IsFq1Free` | F_{q,1}-freeness of G |
| `ChoeJung2502.IsElemBipartiteWith` | Elementary bipartite graph on balanced bipartition U ⊔ W of order 2j + 2 |
| `ChoeJung2502.IsElemBipartite` | Induced subgraph G[S] is elementary bipartite of order 2j + 2 |
| `ChoeJung2502.InducesFq2` | Induced subgraph G[T] belongs to F_{q,2} (disjoint union H ⊔ K̄_{q-j} with 1 ≤ j ≤ q and H elementary bipartite of order 2j + 2) |
| `ChoeJung2502.IsFq2Free` | F_{q,2}-freeness of G |
| `ChoeJung2502.HasInducedCycle` | Existence of an induced cycle C_m (m ≥ 3) in G |
| `ChoeJung2502.SecantChordalStepQuestion` | Question 7.1 of Choe and Jung: for q ≥ 3, every F_{q,1}-, F_{q,2}-, and C_{2q+3}-free finite simple graph is F_{q+1,1}-free (Corollary 2(a) for q ≥ 3) |
| `ChoeJung2502.heredity_to_univ` | Reduction from an induced subgraph G_0[W_0] ∈ F_{q+1,1} to a critical graph G on V = W_0 |
| `ChoeJung2502.crit_card_ge` | Vertex lower bound n ≥ 2q + 3 from F_{q,1}-freeness and criticality (Lemma 3(4)) |
| `ChoeJung2502.crit_connected` | Connectedness of the critical graph G (proved directly from F_{q,1}-freeness in Lean; via factor-criticality in Lemma 6(1)) |
| `ChoeJung2502.GalleryIn` | Sequence D_0, ..., D_r of (q+1)-independent sets with |D_t ∩ D_{t+1}| = q inside a bounding set |
| `ChoeJung2502.gallery_exists` | Gallery connectivity between any two (q+1)-independent sets inside their union from F_{q,2}-freeness (Lemma 4) |
| `ChoeJung2502.monodromy_spanning_step` | Existence of adjacent (q+1)-independent sets D, D' with A ∪ D ∪ D' = V (monodromy counterpart of Lemma 5) |
| `ChoeJung2502.endgame_hasInducedCycle` | Pinning down n = 2q + 3, 2-regularity, and extracting an induced cycle C_{2q+3} (Theorem 1) |
| `ChoeJung2502.answer` | Boolean witness true (affirmative answer to Question 7.1) |
| `ChoeJung2502.main_target` | Main target theorem settling Question 7.1 affirmatively for all q ≥ 3 (Corollary 2(a)) |

**Scope:** Proves ChoeJung2502.main_target with ChoeJung2502.answer = true, establishing SecantChordalStepQuestion for all n q : ℕ with 3 ≤ q and all G : SimpleGraph (Fin n): if IsFq1Free G q, IsFq2Free G q, and ¬ HasInducedCycle G (2 * q + 3), then IsFq1Free G (q + 1). Independently verified via math-check using only standard Lean axioms (propext, Classical.choice, Quot.sound). All internal helper theorems in HelperStructure.lean and HelperMonodromy.lean are proved for 1 ≤ q.

**Mechanization boundary:** The affirmative resolution of Question 7.1 for all integers q ≥ 3 and all finite simple graphs (ChoeJung2502.main_target with ChoeJung2502.answer = true) is formally verified in Lean using only standard axioms across Defs.lean, HelperStructure.lean, HelperMonodromy.lean, and Solution.lean. The standalone classification statement G ≅ C_{2q+3} at q = 1, 2 (though all internal helper lemmas hold for q ≥ 1), the simplified two-deletion coloring presentation in Lemmas 5 and 6 of the Research Note, and the algebraic deduction of Corollary 2(b) from Choe and Jung's Theorem 1.3, Lemma 2.10, and Proposition 4.19 are proved in prose in the Research Note.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=5 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `62f3310a0134832e…`, `Defs.lean` `3191d01a3ff501f0…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; Python 3 standard library only). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Standard library only (no third-party packages required).

```bash
git clone https://github.com/linh-math-proofs/choe-jung-2502-20987-q71
cd choe-jung-2502-20987-q71
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms ChoeJung2502.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`HelperMonodromy.lean`](HelperMonodromy.lean), [`HelperStructure.lean`](HelperStructure.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_choe_jung_2502_20987_q71,
  author       = {Linh V. H. Le},
  title        = {Uniqueness of the Odd-Cycle Obstruction for Higher Secant Complexes},
  year         = {2026},
  doi          = {10.5281/zenodo.24877992},
  url          = {https://doi.org/10.5281/zenodo.24877992}
}
```
