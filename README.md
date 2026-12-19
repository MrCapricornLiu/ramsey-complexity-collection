# Refutation Complexity of Random Ramsey Formulas and Multicolor Ramsey Lower Bounds

Nine preprints on clique formulas, proof complexity and multicolor Ramsey numbers. Each paper includes a PDF, self-contained LaTeX sources and an appendix mapping its results to a shared Lean 4 development.

For a starting point, **C0** proves simultaneous polynomial calculus degree and parity-resolution size lower bounds for binary Ramsey formulas across all vertex labelings. **C3** counts how many input clauses are needed to rule out a clique and an independent set. **C4** asks how close a proof can come to the resulting lower bound on its number of lines. For edge colorings, **C5K** gives a six-page construction for two fixed clique sizes.

## Clique formulas and refutations

### C0 · Polynomial Calculus and Resolution over Parities on Random Ramsey Formulas

For a random graph on $N=2^m$ vertices with edge probability $1/2$, the binary Ramsey formula asserts that there is a clique or an independent set of size $3m$. With high probability, refuting the formula requires polynomial calculus degree $\Theta(m^2)$ over every field and $2^{\Theta(m^2)}$ nodes in resolution over parities, simultaneously for every vertex labeling and even after an adversary changes up to $N^{2-\varepsilon}$ edges. The proof controls all fields on a single random multipartite sample using two rounds of edge exposure, integer minors and a common multiplier argument.

[PDF](papers/C0/paper.pdf) · [LaTeX](papers/C0/source/) · [Lean coverage](papers/C0/source/verification.tex) · [C0 proof index](verification/C0/INDEX.md)

### C1 · How Many Vertex Names Must Move to Make Binary Clique Hard?

In a binary encoding, permuting the vertex names can change what a single bit reveals. On a fixed family of complete multipartite graphs, the paper determines the worst regular resolution tree size up to constants in the exponent as a function of the number of names moved. The same permutations can force high polynomial calculus degree and large refutations in resolution over parities when the budget is large enough.

[PDF](papers/C1/paper.pdf) · [LaTeX](papers/C1/source/) · [Lean coverage](papers/C1/source/verification.tex)

### C2 · Polynomial Calculus Lower Bounds for Random Clique with Ordered or List-Restricted Positions

Requiring the vertices to appear in increasing order removes the symmetry among positions. The paper proves polynomial calculus size lower bounds over every field, simultaneously for all vertex orders, and treats fixed lists that can overlap arbitrarily. For unordered full lists at edge density $1/2$, it determines the leading exponent for a count of vertex supports at one level of the proof.

[PDF](papers/C2/paper.pdf) · [LaTeX](papers/C2/source/) · [Lean coverage](papers/C2/source/verification.tex)

### C3 · Sharp Thresholds for Transversals with Random Allowed Pairs

How many pairs of labels must be forbidden to leave few valid choices of one label per list? A random graph specifies which pairs must remain available. Two sharp thresholds give different answers for a total budget and for a budget on every subset of positions. In the binary Ramsey formula, a minimum unsatisfiable subformula contains a $4/9+o(1)$ fraction of all clauses with high probability. Near-minimizers concentrate on a small set of positions for each selector value.

[PDF](papers/C3/paper.pdf) · [LaTeX](papers/C3/source/) · [Lean coverage](papers/C3/source/verification.tex)

### C4 · Short Semantic Refutations of Random Ramsey Formulas Below the Local Degree Bound

If the smallest unsatisfiable subformula uses $u$ clauses, every refutation with one clause per input and at most two premises per inference needs at least $2u-1$ nodes. On a random graph, semantic resolution over polynomial equations over the binary field approaches this bound while keeping the degree below the threshold for certifying a single violation locally. The construction lets many branches reuse the same lines.

[PDF](papers/C4/paper.pdf) · [LaTeX](papers/C4/source/) · [Lean coverage](papers/C4/source/verification.tex)

### C5 · The Cost of Strict Inputs in Semantic Refutations of Ramsey Formulas

A semantic proof may start either from an input equation or from a consequence of that equation. If the factor-degree bound covers all input degrees, requiring the input itself costs at most $\lfloor M/2\rfloor$ extra distinct nonzero product functions on $M$ variables. A family of Ramsey formulas incurs an additive cost of order $M$. A related detection problem on a random multipartite graph has exact minimum dimension $r^2$ in the stated range.

[PDF](papers/C5/paper.pdf) · [LaTeX](papers/C5/source/) · [Lean coverage](papers/C5/source/verification.tex)

### C6 · Algebraic Proofs of Clique under Graph-Dependent Encodings

For a random graph on $2^m$ vertices, each of the $3m$ clique positions may use its own representation by $O(m)$ scalar features. Even when the field and these features are chosen after seeing the graph, polynomial calculus requires a multiplication operand of degree $\Omega(m^2)$ with high probability. The paper also gives size lower bounds for semantic proofs over fields of bounded order.

[PDF](papers/C6/paper.pdf) · [LaTeX](papers/C6/source/) · [Lean coverage](papers/C6/source/verification.tex)

## Multicolor Ramsey numbers

### C5K · Multicolor Ramsey Lower Bounds for Cliques of Orders Four and Six

For $k$ colors, successive lifts of a coloring give lower bounds of the form $k^{(a-o(1))k}$ with $a=4/9$ for a clique of order four and $a=19/27$ for order six. A partition for each color limits how many vertices of a monochromatic clique can lie in one block when the clique meets another block.

[PDF](papers/C5K/paper.pdf) · [LaTeX](papers/C5K/source/) · [Lean coverage](papers/C5K/source/verification.tex)

### C5R · A Local Lemma Bound for Multicolor Ramsey Numbers

For all sufficiently large clique orders $t$, one bound applies to every number of colors $\ell\ge 3$. The construction combines ordered graphs with a two-color completion using the Lovász local lemma. In particular it gives $R_3(t)\ge (1-o(1))(2t/e)2^t$.

[PDF](papers/C5R/paper.pdf) · [LaTeX](papers/C5R/source/) · [Lean coverage](papers/C5R/source/exact.tex#L65)

## Proofs and reproduction

The [Lean sources](formal/) are shared across the collection. For C1–C6, C5K and C5R, each [verification profile](VERIFICATION.md) selects an import root, a list of theorem–goal pairs and the evidence for that list; C0 builds on the same shared Lean 4.35.0 development and keeps its standalone [verification report](verification/C0/VERIFICATION.md), [proof index](verification/C0/INDEX.md) and edge-change proof in [verification/C0/](verification/C0/). Formal coverage varies by result. For example, C3 formalizes the total-cost result for the binary Ramsey application and gives the unrestricted-length argument in the paper.

- [Browse theorem statements and proofs](verification/INDEX.md) (C1–C6, C5K, C5R), [look up a name from a paper](verification/NAMES.md), or open the [C0 proof index](verification/C0/INDEX.md)
- [Switch papers in Overleaf](REPRODUCE.md#overleaf) using the root [overleaf.tex](overleaf.tex)
- [Build the papers, check the records or replay the proofs](REPRODUCE.md)
- [File checksums](SHA256SUMS)

## Citation

If you use this collection, its preprints, or the Lean 4 formalizations, please cite this repository (also available via GitHub's **Cite this repository** button from [CITATION.cff](CITATION.cff)):

```bibtex
@misc{liu2026ramseycomplexity,
  author       = {Chenghao Liu and {GPT 6.3 Astra}},
  title        = {Refutation Complexity of Random Ramsey Formulas and Multicolor Ramsey Lower Bounds},
  year         = {2026},
  howpublished = {\url{https://github.com/MrCapricornLiu/ramsey-complexity-collection}}
}
```

## License

The papers and documentation are available under CC BY 4.0. The code and verification records are available under the MIT License. See [LICENSE](LICENSE).
