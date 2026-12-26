# Higher-arity latent common causes: classifying four-node causal graphs, refuting binary and support conjectures, and separating arbitrary-arity confounders

Chris Blaschke (Ax0s) · Preprint, not peer reviewed · [Paper (PDF)](paper/causal-latent-hyperedges.pdf) · [All versions on Zenodo](https://doi.org/10.5281/zenodo.24771019) · [All our research](https://github.com/chrisblaschke/research)

Can we test a causal model just by listing which outcomes are possible, without counting how often they occur? Not always. One model in this paper can produce any nonempty list of outcomes, but it cannot reproduce the probabilities you get when a fair coin routes a three-valued input to one of two recipients. With a binary input, no probability table can rule out that model.

## Results

### Four observed variables

The three graphs in [Khanna et al., Table III](https://doi.org/10.1103/PhysRevResearch.6.023038) have the same visible arrows: $A\to B$, $B\to C$, $B\to D$ and $C\to D$. They differ in which variables share hidden causes. The paper uses the labels $G_e,G_f,G_g$ from [Maciel Ansanelli, Wolfe and Spekkens, Figure 7.2](https://arxiv.org/pdf/2502.07891v3#page=48).

- **Probabilities.** All three graphs are nonalgebraic: they impose no observed conditional independences but exclude some joint distributions. For example, take $A$ uniform on three symbols and $B$ an independent fair bit. Output $(C,D)=(A,0)$ if $B=0$ and $(0,A)$ otherwise. None of the three can do this (Theorem 2). All three realize every joint law when $A$ is binary, for any finite alphabets of $B,C,D$ (Theorem 4).
- **Supports.** A support lists the outcomes with positive probability. $G_g$ realizes every nonempty support at every finite alphabet size. The paper proves this for $G_e$ and $G_f$ when $A$ has at most three values **or** $B$ has at most two (Theorems 9–10). Together the probability and support examples refute Conjectures 1 and 3 of Maciel Ansanelli, Wolfe and Spekkens.
- **Classification.** Combined with Khanna et al.'s census, the result gives 1,813 algebraic and 996 nonalgebraic graphs up to relabeling. The Henson–Lal–Pusey criterion is necessary for algebraicity through four observed nodes. Theorem 7 orders all seven graphs in Figure 7.2 by inclusion of their classical probability models, including $G_e < G_f < G_g < K$, where $K$ allows every law. This distinguishes the five pairs singled out in [Elie Wolfe’s November 2026 notes, §3.3](https://github.com/eliewolfe/mDAG-analysis/blob/361c9f900542a40f33d78ec4175ab203c6059b5b/manuscript/open_classes.md#33-new-classical-equivalences-through-the-upward-rule).

### More receivers

In the shared-$X$ family, $A$ feeds a switch $B$ that feeds $m\ge 2$ receivers. Earlier receivers may send to later ones. A hidden cause $X$ connects the switch to all receivers. Each set of $r$ receivers shares a separate hidden cause with $A$, where $1\le r<m$. There is no direct arrow from $A$ to a receiver and no hidden cause shared by $A$ and $B$.

- For a uniform input on $n$ symbols and an independent uniform switch, only the selected receiver copies the input; the others output constants. Compatibility requires $n^{m-r}\le m^m$ (Theorem 11). The least reach $r$ allowing every finite support is $\tau(2)=1$ and $\tau(m)=2$ for $m\ge3$ (Theorems 12–14).
- With no prescribed input distribution, one binary reading cannot distinguish this family from a model allowing a common cause of $A$ and all receivers. The count of two readings on the same record can: $k_{\mathrm{obs}}(m,r)=3$ recorded outcomes. The readings use distinct known rates for distinct input symbols and fresh, conditionally independent noise (Theorem 16).
- The least number of **positive input symbols** in an incompatible independent switch, allowing biased switches, satisfies $m!+1\le k_{\mathrm{sw}}(m,m-1)\le m(m-1)^{m-1}+1$ (Theorem 17).

## What this paper does not claim

The results concern classical observational distributions on finite observed alphabets, with independent hidden causes of unrestricted size. They do not establish a quantum advantage, prove the general Henson–Lal–Pusey conjecture beyond four nodes, or give a sample-size guarantee for detecting a violation.

## Verify

On Linux with [uv](https://docs.astral.sh/uv/), run from the repository root. The default checks take about two minutes on a CPU. `uv` obtains Python 3.12 and `python-sat` as needed.

```sh
bash verify/run_all.sh         # quick checks, also run in CI
bash verify/run_all.sh --full  # optional extended replay
```

The [scripts](verify/) check finite examples, including exact probability and support constructions, a bundled certificate, small SAT instances, calibrated measurements and switch bounds. `--full` adds all 262,143 nonempty supports at alphabet sizes `(3, 3, 2, 1)` and a second seed for the pair-cover construction. These checks do not prove the general theorems or rerun the earlier census.

## Build the paper

With [Tectonic](https://tectonic-typesetting.github.io/) installed, run from the root. The bibliography is included.

```sh
(cd paper && tectonic causal-latent-hyperedges.tex)
```

## Known corrections

**Version 1.0.0, §6, “Completing the seven-graph order”.** The two exclusions require strict inequalities. For the binary switch with $r=P(B=0)$, the law lies in $G_a$ but not $G_c,G_d$ when $r<1/2$, and in $G_c$ but not $G_a,G_b$ when $r>1/2$. At equality both constructions work. Theorem 6 already uses strict inequalities; the order in Theorem 7 is unchanged.

**Theorem 14, last sentence.** Two blocks alone do not guarantee that every finite support is possible. For example, grouping the last two receivers of $G_1^{(3)}$ together gives two blocks but adds no shared cause. The cutoff of two holds for ordered contiguous blocks under Theorem 12’s assumptions: each block has a single root covering $A$ and the whole block, and $X$ connects the switch to all receivers. The impossibility for three or more disjoint blocks stands under the broader assumptions of Theorem 14.

**Later work on Theorem 9.** An unrefereed, computer-assisted preprint by [Faghihi and Saki, Theorem 16](https://doi.org/10.5281/zenodo.24887119) extends the support result for $G_e$ from three to eight active values of $A$ for arbitrary finite $B,C,D$. This covers $G_f$ by inclusion. The unrestricted case remains open as of December 25, 2026.

## Versions

- 2026-12-03 · [1.0.0](https://doi.org/10.5281/zenodo.24771020) · Initial preprint and verification scripts.

## Cite

Use [CITATION.cff](CITATION.cff) to cite the preprint.

## License and AI disclosure

[CC BY 4.0](paper/LICENSE) for the paper; [MIT](LICENSE) for the code. AI systems helped develop proofs, write code, check results and draft the manuscript. The work has not undergone human peer review. Chris Blaschke takes full responsibility for it.
