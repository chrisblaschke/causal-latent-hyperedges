# Editing the manuscript

The paper asks which hidden common causes an observer can distinguish. The strongest of the seven candidate graphs can reproduce every nonempty set of possible records on finite observed alphabets, yet some assignments of probabilities to those records are impossible. Keep the main article within 5–15 pages and let the abstract state the scientific contribution and its significance in words, without numerical values.

## Revise one passage

Find the inference the reader is being asked to make. Identify what a node sees, what it must produce, and which assumption makes that possible or impossible. Write that step in ordinary language before naming the proof technique.

**Before**

> The disjointness argument forces singleton rows at the stated bias.

**After**

> Fix the value of the source that receiver C shares with A. Suppose it leaves two input symbols possible. For either symbol, the switch calls C on three fifths of trials. For each symbol, the selector inputs that can send it to C therefore cover at least three fifths of the same independent probability space. Those sets overlap. There C sees the same inputs and would have to give two different answers. Its source must already determine the symbol.

The example in `fig:list-budget` illustrates this step. The product-measure calculation belongs in `app:decoder`. A reader entering at the subsection heading needs the graph, the task, and the assumption of perfect copying close at hand. Put a useful aside in a footnote and use brief italics for the word that changes the inference.

## Decide what the reader needs

- Keep the experimental question, one worked example, and the reason the proof works in the main text. Use the appendix for the general construction and its exceptional cases. Give the reader the consequence they need before linking to the proof.
- Open each section with the question its result answers. Close it by saying which feature of the graph the observation exposed or which ambiguity remains. For example, tell the reader why three symbols expose a failure of saturation and why four symbols make two independent bits easy to see.
- Choose a figure for the comparison the reader must make. In `fig:opening`, aligning the same records across two probability columns lets the reader see exactly what changed.
- Use *distribution*, *probability*, and *realizable* for observed data. Keep terms such as *mDAG* and *algebraic* when they identify a precise scientific concept. For a hidden source, “reaches both receivers” identifies the relevant feature more precisely than a number alone.
- In TikZ, reuse the node shapes, source labels, and arrow styles in `fig:seven`. Keep observed nodes and shared sources in fixed positions across panels. Label each hidden source with a capital Λ and its children in the subscript, as in `\latent{AD}`. Draw the observed arrows straight. In Figure 2 the selector $B$ and receivers $C,D$ alternate with the pairwise sources around a regular hexagon. Place $A$ at the apex of the regular pentagon on $CD$. Extend its two upper sides until the centers of $\Lambda_{AC},\Lambda_{BC},D$ line up on the left-hand construction and $\Lambda_{AD},\Lambda_{BD},C$ on the reflected one. The README reproduces `fig:order` from the PDF. If its arrows or annotations change, refresh that image from the revised figure.
- Match each verdict to its evidence. A construction must specify inputs available at each node. A witness must certify exclusion. A feasible point establishes feasibility for the relaxation examined. State which alphabets or branch probabilities a claim covers, especially at equality and at endpoints.
- Name the comparison set next to a classification claim. A downward path in the seven-graph order runs from the graph with the larger set of distributions to the graph whose distributions it contains. Settling the four-node algebraicity census answers a different question from determining the global observational order.
- Credit the published result where it enters the argument. For redrawn graphs, identify the source panels and any change of order in the caption, as in `fig:seven`. Give examples scientific names that readers can recognize without knowing the repository.

## Review the revision from different starting points

When several editors work together, let one read only the figures, one reconstruct the causal argument, and one check the scope against the cited paper. Compare what each believes the paper proved. A disagreement often identifies the exact caption or sentence to revise.

- **Read the pictures first.** Cover the prose. Can the caption and marks tell you what was measured, how to read each panel, and what was established? In `fig:switch-bias`, a horizontal position specifies which receiver is selected and how often. Recoding the bit leaves that position fixed. Prefer exact fractions when comparing thresholds. Use labels or shapes as well as color, and inspect labels, arrowheads, and spacing at publication size.
- **Try to break the argument.** Trace one successful construction and one excluded distribution. Check hidden-source independence, the direction of each arrow, the conditioning event, and what changes when a branch has zero probability. Ask separately what follows for the support and for the distribution.
- **Read along a link.** Use `\cref{def:switch}`, `\cref{thm:all-supports}`, and the panel macros such as `\Gg` when referring to those objects. Open the compiled PDF at a section heading, follow a claim to its theorem or figure, and check that the destination supplies the promised statement.
