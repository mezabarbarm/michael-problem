# The existence of Michael spaces is independent of ZFC

**[Gabriel Fernandes](mailto:fernandes@icmc.usp.br)** · **[Renan Maneli Mezabarba](mailto:rmmezabarba@uesc.br)**

[![Download PDF](.github/assets/download-pdf.svg)](https://mezabarbarm.github.io/michael-problem/?download=1)

[Read the manuscript](https://mezabarbarm.github.io/michael-problem/michael.pdf) · [LaTeX source](michael.tex) · [Lean formalization](lean/)

**Working draft, 18 December 2026.**

Following the convention of the manuscript, a **Michael space** is a Lindelöf space $X$ such that the product $X \times \mathbb{P}$ is not Lindelöf, where $\mathbb{P}$ denotes the space of irrational numbers.

**Michael’s problem** asks whether ZFC proves the existence of a regular Michael space.

Michael constructed such a space under CH. We construct a forcing extension in which $X \times \mathbb{P}$ is Lindelöf for every Lindelöf space $X$, without any separation assumptions.

## Reading the paper

Start with [Theorem 1.1](michael.tex#L72) and the [proof outline](michael.tex#L86). A cover without a countable subcover would give a family of reals. Whether a common bound exists on certain finite intervals determines which of [the two compact sets](michael.tex#L245) yields a contradiction. The [iteration](michael.tex#L434) uses the forcings constructed in [Section 2](michael.tex#L804) and [Section 3](michael.tex#L1495).

[Section 4](michael.tex#L2075) gives the independence result and its formulation in terms of Michael sequences. [Corollary 4.4](michael.tex#L2162) addresses five questions about productively Lindelöf spaces and the Menger and Hurewicz properties. [Section 4.3](michael.tex#L2270) extends Miller’s result on compact subsets of the Baire space to arbitrary ground models.

## How we got here

For several weeks, Astra 6 and then Astra 6.2 worked with Fable on Michael’s problem. They obtained some partial results and a few others only tangentially related to the problem. None answered the question. We kept going because our goal was to prove in ZFC that a Michael space exists or to show that its existence is independent of ZFC.

As soon as Astra 6.3 became available, we gave it the earlier work. After about twelve hours, it produced the proof of independence. The AI contribution included both the mathematical argument and the drafting of the paper. Both authors take full responsibility for the contents of the paper.

## Why GitHub before arXiv?

We think the argument is ready for other people to read. Before submitting the paper to arXiv, we plan to simplify the proof where we can and make the exposition easier to follow. We have expanded the bibliography to document the arguments we use and the questions our results address.

## Lean formalization

The formalization proves the main independence result using the [earlier proof and numbering](https://github.com/mezabarbarm/michael-problem/blob/68137df6ef7bd42bc21e3c9f1ca14bbe8ab19184/michael.tex#L1490). For the second forcing, it uses an ultrafilter under CH. Theorem 1.5 and Section 3 of the current manuscript use an ideal in ZFC. The new applications in Section 4 are outside the scope of the formalization.

Start with [Theorem 1.1](lean/Michael/Article/Main.lean) or the [independence statements](lean/Michael/Model/GroundMichaelIndependence.lean). The [Lean guide](lean/README.md) maps the proof to the source files and explains how to reproduce the checks.

## Building the paper

Each push to `main` triggers [GitHub Actions](https://github.com/mezabarbarm/michael-problem/actions/workflows/paper.yml) to compile the manuscript and check its cross-references. After a successful build, [GitHub Pages](https://mezabarbarm.github.io/michael-problem/) serves the updated PDF at the same address.

To build the paper locally, run `pdflatex -halt-on-error michael.tex` twice from the repository root. The references are included in the source.

## License

The manuscript and documentation are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Our Lean formalization and scripts are released under the [MIT License](LICENSE). The [BooleanValuedAnalysis sources](lean/vendor/BVA/) retain their [Apache 2.0 license](lean/vendor/BVA/LICENSE).
