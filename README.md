# An Affirmative Answer to Question 7.1 of Choe and Jung on Higher Secant Complexes

**Author:** Linh V. H. Le · [Read the paper (PDF)](NOTE.pdf) ([`NOTE.tex`](NOTE.tex))  
**Zenodo Archive:** [10.5281/zenodo.24877992](https://doi.org/10.5281/zenodo.24877992)

Choe and Jung (*A Fröberg type theorem for higher secant complexes*, `arXiv:2502.20987`, Question 7.1) asked whether every finite simple graph that is $\mathcal{F}_{q,1}$-, $\mathcal{F}_{q,2}$-, and $C_{2q+3}$-free for an integer $q \ge 3$ is necessarily $\mathcal{F}_{q+1,1}$-free. We prove that it is, for every $q \ge 1$, which removes the lower-secant hypothesis from their Corollary 1.4. The note gives a complete, self-contained proof; the sorry-free Lean 4 formalization covers the affirmative answer to Question 7.1 for $q \ge 3$.

## Build and Verification

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.35.0`):

```bash
tectonic NOTE.tex
lake exe cache get
lake build
```

`Challenge.lean` states the question (`ChoeJung2502.main_target`, with the Boolean `ChoeJung2502.answer` as the placeholder); `Solution.lean` (with `HelperStructure.lean` and `HelperMonodromy.lean`) proves it with `answer = true`, using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Contact & License

Contact: `vhlinhle@gmail.com` · Licensed under [Apache-2.0](LICENSE).
