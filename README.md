# What probabilities reveal about hidden common causes

Chris Blaschke (Ax0s) · [Read the paper (PDF)](paper/causal-latent-hyperedges.pdf) · [LaTeX source](paper/causal-latent-hyperedges.tex)

A switch chooses which of two receivers must copy a random symbol. Start with three equally likely symbols. The strongest of seven candidate causal graphs can explain the experiment when the first receiver is called two thirds of the time. Call it three fifths of the time and the graph fails. The same six records are possible in both experiments. What changed is how often the second receiver must give the right answer with the information available to it.

## Which graphs can explain the same data?

The seven graphs have the same observed arrows. The input `A` reaches the selector `B`, the selector reaches both receivers, and receiver `C` can send a message to receiver `D`. They differ in who shares a hidden cause. In one graph each pair among `B`, `C`, and `D` has its own source of randomness. In another, all three can read the same source. Can the observations distinguish these arrangements?

<a href="paper/causal-latent-hyperedges.pdf"><img src="paper/figures/seven-graph-order.png" width="620" alt="Strict inclusions among the seven graphs. From a go to b or e, from c to d or e, from b, d, or e to f, from f to g, and from g to the saturated reference K." /></a>

Read an arrow upwards. The upper graph can generate every distribution the lower one can, and at least one more. Following paths settles all 21 pairs within the family. Fifteen pairs are strictly ordered. For each of the other six, each graph can explain something the other cannot. Figure 2 shows the seven graphs themselves. Figure 3, reproduced above, shows their order.

**What the classification settles.** Even the strongest candidate, `G_g`, excludes distributions, although it realizes every nonempty support on every finite choice of observed alphabets. A support records which outcomes have positive probability. Separating `G_g` from the saturated reference `K` therefore requires information about frequencies. The seven graphs impose no observed conditional independences. Excluding even one distribution from the strongest therefore settles the last three cases in the four-node *algebraicity* census, which asks whether the conditional independences capture all observable restrictions. The full observational order of four-node mDAGs remains open. [Khanna et al., Tables II–III](https://doi.org/10.1103/PhysRevResearch.6.023038) · [Ansanelli et al., Figures 7.2–7.3](https://arxiv.org/pdf/2502.07891v3#page=48)

## A route through the paper

| Reader’s question | Where to look |
| --- | --- |
| How can six possible records give two different verdicts? | Figure 1 gives both probability tables. Section 3 explains why the more frequently chosen receiver must already know the symbol. |
| Which hidden source does a switch detect? | Figures 5–6 contrast a shared parity bit with separate pairwise sources and show exactly how often each receiver can be selected. |
| Can the argument tolerate mistakes? | Section 3.4 and Appendix D give observable probability and entropy inequalities. One ternary example still violates an entropy bound when every record has positive probability. |
| How can every support have an explanation? | Figure 8 shows how accepting an occasional correct guess covers every switching record. Section 4 and Appendix E extend the construction to arbitrary supports. |
| What carries over to more receivers or to coarse measurements? | Section 5 and Appendix F study how many receivers each hidden source must reach, and what two calibrated readings of the same symbol can reveal. |

The main text runs to nine pages. A question-by-question guide to the proofs opens the appendices on page ten. [Manuscript PDF](paper/causal-latent-hyperedges.pdf)

## Build and edit the manuscript

Use pdfLaTeX with `latexmk`, the Quantum journal class, and TeX Live packages including `newtx`, TeX Gyre, TikZ, `savetrees`, and `cleveref`. If `quantumarticle.cls` is missing from your TeX installation, place the official class beside the manuscript `.tex` file or install it on your TeX path. [Quantum journal class, v6.1](https://github.com/quantum-journal/quantum-journal/blob/v6.1/quantumarticle.cls)

From the repository root, run

```sh
latexmk -cd -pdf -bibtex- -outdir=../.build/paper paper/causal-latent-hyperedges.tex
```

The PDF is written to `.build/paper/causal-latent-hyperedges.pdf`. The source reads the checked-in bibliography directly. For future revisions, the manuscript guide works through a proof paragraph before and after editing and shows how to review a figure without its surrounding text. [Bibliography](paper/causal-latent-hyperedges.bbl) · [Guide for authors and editing agents](paper/AGENTS.md)

## Computational materials

The original release includes finite examples, rational calculations, and small SAT certificates. The folder numbers follow the organization of that release. The current manuscript gives the mathematical proofs in its appendices. To run the archived checks on Linux with `uv` and Python 3.12, use either command from the repository root. [Verification sources](verify/) · [uv](https://docs.astral.sh/uv/)

```sh
bash verify/run_all.sh          # quick checks used by CI
bash verify/run_all.sh --full   # also enumerate 262,143 supports and run a second seed
```

## Citation, licenses, and related work

The December 3, 2026 archive contains version 1.0.0 under the earlier title beginning *Higher-arity latent common causes*. To cite that release, use its version DOI. To identify the manuscript above exactly, link to the PDF at the Git commit you consulted. [Archived release](https://doi.org/10.5281/zenodo.24771020) · [All archived versions](https://doi.org/10.5281/zenodo.24771019) · [Release citation](CITATION.cff)

The manuscript and its figures are available under CC BY 4.0. The verification code is available under the MIT license. Chris Blaschke’s acknowledgment of AI assistance and statement of responsibility appear at the end of the paper. [Paper license](paper/LICENSE) · [Code license](LICENSE)

Related projects by the author study hypergraph cut certificates and circuit lower bounds for spanning trees. [Hypergraph cut certificates](https://github.com/chrisblaschke/hypergraph-cut-certificates) · [Expander spanning trees](https://github.com/chrisblaschke/expander-spanning-trees) · [Project hub](https://github.com/chrisblaschke/nary-causal-hypergraphs)
