# Higher-arity latent common causes: classifying four-node causal graphs, refuting binary and support conjectures, and separating arbitrary-arity confounders

Chris Blaschke (Ax0s) · Preprint · Version 1.0.0 · [Paper (PDF)](paper/causal-latent-hyperedges.pdf)

## Abstract

We resolve the three remaining unclassified four-observed-node marginal DAGs (mDAGs) from Table III of Khanna, Ansanelli, Pusey, and Wolfe (Phys. Rev. Research 6, 023038, 2024): all three graphs (`G_e`, `G_f`, `G_g`) are nonalgebraic, with no finite bound on latent alphabets. Sachs, Gabriel, Evans, and Sjölander (`arXiv:2601.11242v4`, revised November 24, 2026) still report these three cases as unresolved. Combined with Khanna et al.'s census of the other 2,806 four-node graphs, and using Theorem 6 to independently rule out the four Table II graphs without leaning on the misprinted support in Khanna et al. Eq. (18), this confirms necessity of the Henson-Lal-Pusey (HLP) criterion through four observed nodes. General HLP necessity at five or more nodes remains open.

Our classification refutes Conjecture 1 and every reading of Conjecture 3 of Ansanelli, Wolfe, and Spekkens (`arXiv:2502.07891v3`, Journal of Causal Inference 14, 2026) and answers the related open questions of Ansanelli (2021) and Khanna et al. (2024). For the seven hard graphs of AWS Figure 7.2, we settle all five remaining comparable pairs in Elie Wolfe's November 2026 working notes (`open_classes.md`, Section 3.3) for classical observational distributions. In the shared-`X` family `G_r^(m)`, the exact support-blindness threshold is `tau(2) = 1` and `tau(m) = 2` for `m >= 3`. When the fine marginal of `A` is not prescribed, one binary reading of `A` cannot distinguish the models, whereas the count of two conditionally independent calibrated readings can; a separate bound brackets the number of positive fine symbols needed for an incompatible independent switch.

## Main results

- All three remaining four-node Table III mDAGs are nonalgebraic. Together with the existing census, this confirms HLP necessity through four observed nodes.
- `G_e` realizes all joint laws when `A` is binary; `G_g` realizes every nonempty finite support but not every probability law. These results refute AWS Conjectures 1 and 3.
- The seven Figure 7.2 graphs have the partial order given in Theorem 7, including the strict chain `G_e < G_f < G_g < K`.
- Missing higher-arity latent causes can be detected by probability inequalities. In the shared-`X` model, the threshold for support saturation is `tau(2) = 1` and `tau(m) = 2` for `m >= 3`.
- One binary read of `A` cannot separate the models. Two calibrated binary reads can, and the paper bounds the fine alphabet needed for an incompatible independent switch.

## Build the paper

With [Tectonic](https://tectonic-typesetting.github.io/) installed, run from the repository root:

```sh
(cd paper && tectonic causal-latent-hyperedges.tex)
```

The bibliography is included as `paper/causal-latent-hyperedges.bbl`; no BibTeX step is needed.

## Verify

Run on Linux with [uv](https://docs.astral.sh/uv/) installed. The runner uses Python 3.12, fixed seeds, and CPU only.

```sh
bash verify/run_all.sh        # quick checks, also used in CI
bash verify/run_all.sh --full # expanded audit replay
```

The runner checks finite witnesses, probability and support constructions, the arity classification, and the measurement and switch bounds. It runs exact rational or integer checks and small SAT instances; the proofs do not rely on SAT tables. `--full` also enumerates all 262,143 nonempty `(3, 3, 2, 1)` supports in `verify/65/` and replays `verify/75/` with its second seed.

The numbered `verify/` folders match the executable verification sections in the paper. `verify/62/` uses a bundled certificate input; the verifier checks its hash and replays the finite certificates.

## Companion work

This paper uses hyperedges to represent shared latent causes. The cut certificates paper studies what cut values reveal about hyperedges; the spanning trees paper covers circuit lower bounds and signed cancellation. Neither is a prerequisite for the causal constructions.

- [hypergraph-cut-certificates v1.1.0](https://github.com/chrisblaschke/hypergraph-cut-certificates) · [DOI: 10.5281/zenodo.24732319](https://doi.org/10.5281/zenodo.24732319)
- [expander-spanning-trees v2.0](https://github.com/chrisblaschke/expander-spanning-trees) · [DOI: 10.5281/zenodo.23959688](https://doi.org/10.5281/zenodo.23959688)

Project hub: [nary-causal-hypergraphs](https://github.com/chrisblaschke/nary-causal-hypergraphs).

## License and citation

[MIT](LICENSE) for the verification code; [CC BY 4.0](paper/LICENSE) for the paper. See [CITATION.cff](CITATION.cff) (released December 3, 2026; Zenodo version DOI [10.5281/zenodo.24771020](https://doi.org/10.5281/zenodo.24771020), concept DOI [10.5281/zenodo.24771019](https://doi.org/10.5281/zenodo.24771019)).

## Disclosure

AI systems assisted with proof exploration, adversarial auditing, code verification, and prose editing. Chris Blaschke takes full responsibility for all claims and proofs.
