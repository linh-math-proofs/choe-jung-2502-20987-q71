# Review guide: Uniqueness of the Odd-Cycle Obstruction for Higher Secant Complexes

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.24877992](https://doi.org/10.5281/zenodo.24877992)
- **Source problem:** [arXiv:2502.20987](https://arxiv.org/abs/2502.20987)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 166 | `62f3310a0134832efb9cc16879fcd106f032545dc65a7d2e689001105075fa78` |
| [`Defs.lean`](Defs.lean) | 105 | `3191d01a3ff501f050dc56bbf5215d63ffc299bafa788279a4c21ff0b6e3f1ca` |
| [`comparator.json`](comparator.json) | 15 | `6fbcba89c00bd48e0e07d3c3896e873f43c4dafb8b59c65cb9da033979f8cb20` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `ChoeJung2502.main_target`
- **Exported answer/definition(s):** `ChoeJung2502.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace ChoeJung2502

/-- Subset `C` of vertices forming a clique in `G` (`arXiv:2502.20987v2`, Section 1, p. 1 &
Section 2.3, p. 9): every pair of distinct vertices in `C` is adjacent in `G`. -/
def IsClique {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ ⦃u v : Fin n⦄, u ∈ C → v ∈ C → u ≠ v → G.Adj u v

/-- Independent (edgeless) vertex subset `I` in `G` (`arXiv:2502.20987v2`, Section 1, p. 2,
corresponding to an induced copy of `\overline{K_{|I|}}`). -/
def IsIndepSet {n : ℕ} (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) : Prop :=
  ∀ ⦃u v : Fin n⦄, u ∈ I → v ∈ I → ¬ G.Adj u v

/-- Vertex subset `W` is a union of `q` cliques in `G` (`arXiv:2502.20987v2`, Definition 1.1 &
Definition 4.6(1), pp. 2, 15; equivalent to proper `q`-colorability of the complement of `G[W]`,
verified in `sanity_cliqueCoverable_iff_complColorable`). -/
def IsCliqueCoverable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (W : Finset (Fin n)) : Prop :=
  ∃ f : Fin q → Finset (Fin n),
    (∀ i : Fin q, IsClique G (f i)) ∧ W = Finset.biUnion Finset.univ f

/-- Induced subgraph `G[W]` belongs to `\mathcal F_{q,1}` (`arXiv:2502.20987v2`, Definition 1.1(1)
& Definition 4.6(1), pp. 2, 15): `G[W] ≠ \overline{K_{q+1}}`, `W` is not a union of `q` cliques in
`G[W]`, and every proper subset `W' ⊂ W` is a union of `q` cliques in `G[W]`. -/
def InducesFq1 {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (W : Finset (Fin n)) : Prop :=
  ¬ (W.card = q + 1 ∧ IsIndepSet G W) ∧
    ¬ IsCliqueCoverable G q W ∧
    ∀ ⦃W' : Finset (Fin n)⦄, W' ⊂ W → IsCliqueCoverable G q W'

/-- Graph `G` is `\mathcal F_{q,1}`-free (`arXiv:2502.20987v2`, Section 2.3, p. 9 & Definition 4.6,
p. 15): no induced subgraph of `G` belongs to `\mathcal F_{q,1}`. -/
def IsFq1Free {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) : Prop :=
  ∀ W : Finset (Fin n), ¬ InducesFq1 G q W

/-- Induced subgraph on `U ∪ W` is elementary bipartite with balanced bipartition `U ⊔ W` of size
`(j + 1) + (j + 1) = 2j + 2` (`arXiv:2502.20987v2`, Definition 4.1(1), p. 14): `U` and `W` are
disjoint independent sets of size `j + 1`, and every proper nonempty subset `U' ⊂ U` has strictly
more than `|U'|` neighbors in `W`. -/
def IsElemBipartiteWith {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ)
    (U W : Finset (Fin n)) : Prop :=
  Disjoint U W ∧
    U.card = j + 1 ∧
    W.card = j + 1 ∧
    IsIndepSet G U ∧
    IsIndepSet G W ∧
    ∀ ⦃U' : Finset (Fin n)⦄, U'.Nonempty → U' ⊂ U →
      ∃ N : Finset (Fin n), N ⊆ W ∧ (∀ w ∈ N, ∃ u ∈ U', G.Adj u w) ∧ U'.card < N.card

/-- Induced subgraph `G[S]` is an elementary bipartite graph on `2j + 2` vertices
(`arXiv:2502.20987v2`, Definition 4.1, p. 14). -/
def IsElemBipartite {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ U W : Finset (Fin n), U ∪ W = S ∧ IsElemBipartiteWith G j U W

/-- Induced subgraph `G[T]` belongs to `\mathcal F_{q,2}` (`arXiv:2502.20987v2`, Definition 1.1(2)
& Definition 4.6(2), pp. 2, 15): `G[T] ≅ H ⊔ \overline{K_{q-j}}` for some `1 ≤ j ≤ q`, where `G[S]`
is elementary bipartite on `2j + 2` vertices, `G[I] ≅ \overline{K_{q-j}}`, and there are no edges
between `S` and `I`. -/
def InducesFq2 {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (T : Finset (Fin n)) : Prop :=
  ∃ (j : ℕ) (S I : Finset (Fin n)),
    1 ≤ j ∧ j ≤ q ∧
      Disjoint S I ∧
      S ∪ I = T ∧
      IsElemBipartite G j S ∧
      I.card = q - j ∧
      IsIndepSet G I ∧
      ∀ ⦃s x : Fin n⦄, s ∈ S → x ∈ I → ¬ G.Adj s x

/-- Graph `G` is `\mathcal F_{q,2}`-free (`arXiv:2502.20987v2`, Section 2.3, p. 9 & Definition 4.6,
p. 15): no induced subgraph of `G` belongs to `\mathcal F_{q,2}`. -/
def IsFq2Free {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) : Prop :=
  ∀ T : Finset (Fin n), ¬ InducesFq2 G q T

/-- Graph `G` contains an induced cycle `C_m` of length `m ≥ 3` (`arXiv:2502.20987v2`, Notation 2.1
& Section 2.3, pp. 7, 9). -/
def HasInducedCycle {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) : Prop :=
  3 ≤ m ∧ ∃ v : Fin m → Fin n, Function.Injective v ∧
    ∀ i j : Fin m, G.Adj (v i) (v j) ↔
      (j.val = (i.val + 1) % m ∨ i.val = (j.val + 1) % m)

/-- Standard cycle graph `C_m` on `Fin m` (`arXiv:2502.20987v2`, Notation 2.1(5), p. 7). -/
def cycleGraph (m : ℕ) : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ (j.val = (i.val + 1) % m ∨ i.val = (j.val + 1) % m)
  symm := ⟨fun _ _ h ↦ ⟨Ne.symm h.1, Or.symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Question 7.1 of Choe and Jung (`arXiv:2502.20987v2`, Section 7, PDF p. 26): for every finite
simple graph `G` and every integer `q ≥ 3`, if `G` is `\mathcal F_{q,1}`-, `\mathcal F_{q,2}`-, and
`C_{2q+3}`-free, is `G` necessarily `\mathcal F_{q+1,1}`-free? -/
def SecantChordalStepQuestion : Prop :=
  ∀ (n q : ℕ) (G : SimpleGraph (Fin n)),
    3 ≤ q →
    IsFq1Free G q →
    IsFq2Free G q →
    ¬ HasInducedCycle G (2 * q + 3) →
    IsFq1Free G (q + 1)

/-- Sanity anchor 1 (Source Definition 4.6(1), p. 15): for `q ≥ 1`, `W` is a union of `q` cliques
in `G` iff the complement of `G[W]` admits a proper `q`-coloring. -/
theorem sanity_cliqueCoverable_iff_complColorable {n q : ℕ} (hq : 1 ≤ q)
    (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) :
    IsCliqueCoverable G q W ↔
      ∃ c : ↥W → Fin q, ∀ u v : ↥W, u ≠ v → ¬ G.Adj u.1 v.1 → c u ≠ c v := by
  sorry

/-- Sanity anchor 2 (Sturmfels–Sullivant Theorem 4.7, p. 15): for `q ≥ 1`, every `W` inducing a
member of `\mathcal F_{q,1}` has size at least `q + 2` and contains no `(q + 1)`-independent set. -/
theorem sanity_fq1_card_and_no_indepSet {n q : ℕ} (hq : 1 ≤ q)
    (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (hW : InducesFq1 G q W) :
    q + 2 ≤ W.card ∧
      ¬ ∃ I : Finset (Fin n), I ⊆ W ∧ I.card = q + 1 ∧ IsIndepSet G I := by
  sorry

/-- Sanity anchor 3 (Example 4.4 & Table 4, pp. 14, 17): `C_4` is elementary bipartite on `4`
vertices, lies in `\mathcal F_{1,2}`, and has an induced `4`-cycle. -/
theorem sanity_c4_elemBipartite_and_in_f12 :
    IsElemBipartite (cycleGraph 4) 1 Finset.univ ∧
      ¬ IsFq2Free (cycleGraph 4) 1 ∧
      HasInducedCycle (cycleGraph 4) 4 := by
  sorry

/-- Sanity anchor 4 (Theorem 4.8, p. 15): `C_5 = \overline{C_5}` lies in `\mathcal F_{2,1}`. -/
theorem sanity_c5_in_f21 :
    InducesFq1 (cycleGraph 5) 2 Finset.univ ∧ ¬ IsFq1Free (cycleGraph 5) 2 := by
  sorry

/-- Sanity anchor 5 (Proposition 4.9, pp. 15–16): for `j ≥ 1`, a balanced bipartite graph on
`U ⊔ W` (`|U| = |W| = j + 1`) is elementary bipartite iff `U` and `W` are its only independent sets
of size `j + 1`. -/
theorem sanity_elemBipartite_prop49_two_indepSets {j : ℕ} (hj : 1 ≤ j)
    (G : SimpleGraph (Fin (2 * j + 2))) (U W : Finset (Fin (2 * j + 2)))
    (hdisj : Disjoint U W) (hcov : U ∪ W = Finset.univ)
    (hU : U.card = j + 1) (hW : W.card = j + 1)
    (hiU : IsIndepSet G U) (hiW : IsIndepSet G W) :
    IsElemBipartiteWith G j U W ↔
      ∀ I : Finset (Fin (2 * j + 2)), I.card = j + 1 → IsIndepSet G I → I = U ∨ I = W := by
  sorry

/-- Sanity anchor 6 (Necessity of `C_{2q+3}`-freeness in Question 7.1 at `q = 3`): `C_9` is
`\mathcal F_{3,1}`-free and `\mathcal F_{3,2}`-free, contains `C_9`, and fails `\mathcal F_{4,1}`-freeness. -/
theorem sanity_c9_necessity_at_q3 :
    IsFq1Free (cycleGraph 9) 3 ∧
      IsFq2Free (cycleGraph 9) 3 ∧
      HasInducedCycle (cycleGraph 9) 9 ∧
      ¬ IsFq1Free (cycleGraph 9) 4 := by
  sorry

/-- Open truth polarity of `SecantChordalStepQuestion` (Question 7.1): `true` if every
`\mathcal F_{q,1}`-, `\mathcal F_{q,2}`-, and `C_{2q+3}`-free finite simple graph (`q ≥ 3`) is
`\mathcal F_{q+1,1}`-free; `false` if a counterexample exists. -/
def answer : Bool := sorry

/-- Main target: settle Question 7.1 of Choe and Jung (`arXiv:2502.20987v2`, Section 7, PDF p. 26)
either affirmatively (`answer = true`) or negatively (`answer = false`). -/
theorem main_target :
    if answer then SecantChordalStepQuestion else ¬ SecantChordalStepQuestion := by
  sorry

end ChoeJung2502

end
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** Proves ChoeJung2502.main_target with ChoeJung2502.answer = true, establishing SecantChordalStepQuestion for all n q : ℕ with 3 ≤ q and all G : SimpleGraph (Fin n): if IsFq1Free G q, IsFq2Free G q, and ¬ HasInducedCycle G (2 * q + 3), then IsFq1Free G (q + 1). Independently verified via math-check using only standard Lean axioms (propext, Classical.choice, Quot.sound). All internal helper theorems in HelperStructure.lean and HelperMonodromy.lean are proved for 1 ≤ q.
- **Mechanization boundary:** The affirmative resolution of Question 7.1 for all integers q ≥ 3 and all finite simple graphs (ChoeJung2502.main_target with ChoeJung2502.answer = true) is formally verified in Lean using only standard axioms across Defs.lean, HelperStructure.lean, HelperMonodromy.lean, and Solution.lean. The standalone classification statement G ≅ C_{2q+3} at q = 1, 2 (though all internal helper lemmas hold for q ≥ 1), the simplified two-deletion coloring presentation in Lemmas 5 and 6 of the Research Note, and the algebraic deduction of Corollary 2(b) from Choe and Jung's Theorem 1.3, Lemma 2.10, and Proposition 4.19 are proved in prose in the Research Note.
- **Statement divergences from source paper:** Three transparent differences between the archived Lean formalization and the Research Note: (1) The target proposition SecantChordalStepQuestion quantifies over 3 ≤ q matching Question 7.1 verbatim (while internal lemmas such as endgame_hasInducedCycle hold for 1 ≤ q), whereas Theorem 1 in the Research Note states the classification G ≅ C_{2q+3} directly for all q ≥ 1. (2) The Lean proof in HelperMonodromy.lean obtains the upper bound n = 2q + 3 via global gallery monodromy (monodromy_spanning_step) and proves 2-regularity globally before extracting a longest simple path (endgame_hasInducedCycle), whereas the Research Note presents a shorter prose proof using a direct two-deletion coloring comparison (Lemma 5), factor-critical connectedness at n = 2q + 3 (Lemma 6(1)), and a deterministic gallery-step cycle walk (Lemma 6(2)). (3) The algebraic consequence Corollary 2(b) removing the lower-secant assumption from Corollary 1.4 of Choe and Jung (via their Theorem 1.3, Lemma 2.10, and Proposition 4.19) is deduced in prose from the formalized graph-theoretic theorem and is not separately formalized in Lean.

## 3. Proof architecture and module map

Defs.lean defines cliques, independent sets, q-clique-coverability, the forbidden families F_{q,1} and F_{q,2}, induced cycles, and the target proposition SecantChordalStepQuestion. HelperStructure.lean proves the heredity pullback to a critical graph on Fin n (heredity_to_univ) together with α(G) ≤ q + 1, minimum degree at least 1, clique avoidance, vertex separation by (q+1)-independent sets, the lower bound n ≥ 2q + 3 (crit_card_ge), and connectedness (crit_connected) from F_{q,1}-freeness. HelperMonodromy.lean builds gallery connectivity from F_{q,2}-freeness (gallery_exists), proves the spanning-pair theorem via coloring monodromy (monodromy_spanning_step), and deduces n = 2q + 3, 2-regularity, and an induced (2q+3)-cycle (endgame_hasInducedCycle), which Solution.lean combines to close main_target.

Total Lean source: **5 modules** (**2,586 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 166 | `IsClique` (L13), `IsIndepSet` (L18), `IsCliqueCoverable` (L24), `InducesFq1` (L31), `IsFq1Free` (L38), `IsElemBipartiteWith` (L45), +14 more |
| [`Defs.lean`](Defs.lean) | 105 | `IsClique` (L13), `IsIndepSet` (L18), `IsCliqueCoverable` (L24), `InducesFq1` (L31), `IsFq1Free` (L38), `IsElemBipartiteWith` (L45), +6 more |
| [`HelperMonodromy.lean`](HelperMonodromy.lean) | 1119 | Proper Complement Colorings via Total Maps — `IsProperOn` (L17), `GalleryIn` (L73), `gallery_exists` (L308), `monodromy_spanning_step` (L448), `endgame_hasInducedCycle` (L874) |
| [`HelperStructure.lean`](HelperStructure.lean) | 1158 | 1. Basic Clique, Independent Set, and Clique-Cover Lemmas — `crit_no_indep` (L283), `heredity_to_univ` (L302), `cliqueCoverable_of_fq1Free_no_indep` (L514), `crit_min_deg_pos` (L523), `crit_clique_misses_indep` (L555), `crit_sep_indep` (L671), +3 more |
| [`Solution.lean`](Solution.lean) | 38 | `answer` (L12), `secantChordalStep_true` (L16), `main_target` (L30) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=5 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (Python 3 standard library only) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms ChoeJung2502.main_target'
```
