# The existence of Michael spaces is independent of ZFC

**[Gabriel Fernandes](mailto:fernandes@icmc.usp.br)** · **[Renan Maneli Mezabarba](mailto:rmmezabarba@uesc.br)**

[![Download PDF](.github/assets/download-pdf.svg)](https://mezabarbarm.github.io/michael-problem/?download=1)

[Read the manuscript](https://mezabarbarm.github.io/michael-problem/michael.pdf) · [LaTeX source](michael.tex) · [Lean formalization](lean/)

**Working draft, December 2026.**

Recall that a **Michael space** is a regular Lindelöf space $X$ such that the product $X \times \mathbb{P}$ is not Lindelöf, where $\mathbb{P}$ denotes the space of irrational numbers.

**Michael’s problem** asks whether the existence of a Michael space can be proved in ZFC.

Michael constructed such a space under CH. We construct a forcing extension in which $X \times \mathbb{P}$ is Lindelöf for every Lindelöf space $X$, without any separation assumptions.

For a short route through the argument, start with [the two compact sets](michael.tex#L124), then skip to [the iteration](michael.tex#L1174). The first forcing puts a restriction on any possible rank. The second produces a compact set on which that restriction conflicts with countable capture. The middle sections give the [selection arguments](michael.tex#L344) and the constructions of the [first](michael.tex#L452) and [second](michael.tex#L823) forcings. The [appendix](michael.tex#L1546) covers preservation and the iteration details.

## How we got here

For several weeks, Astra 6 and then Astra 6.2 worked with Fable on Michael’s problem. They obtained some partial results and a few others only tangentially related to the problem. None answered the question. We kept going because our goal was to prove in ZFC that a Michael space exists or to show that its existence is independent of ZFC.

As soon as Astra 6.3 became available, we gave it the earlier work. After about twelve hours, it produced the proposed proof of independence presented here. The AI contribution included both the mathematical argument and the drafting of the paper.

## Why GitHub before arXiv?

We think the argument is ready for other people to read. Before submitting the paper to arXiv, we plan to simplify the proof where we can and make the exposition easier to follow. We will also substantially expand the bibliography and take particular care to cite earlier work accurately and give proper credit.

## Lean formalization

Start with [Theorem 1.1](lean/Michael/Article/Main.lean) or the [independence statements](lean/Michael/Model/GroundMichaelIndependence.lean). The [Lean guide](lean/README.md) maps the proof to the source files and explains how to reproduce the checks.

## Building the paper

Each push to `main` triggers [GitHub Actions](https://github.com/mezabarbarm/michael-problem/actions/workflows/paper.yml) to compile the manuscript and check its cross-references. After a successful build, [GitHub Pages](https://mezabarbarm.github.io/michael-problem/) serves the updated PDF at the same address.

To build the paper locally, run `pdflatex -halt-on-error michael.tex` twice from the repository root. The references are included in the source.

## License

The manuscript and documentation are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Our Lean formalization and scripts are released under the [MIT License](LICENSE). The [BooleanValuedAnalysis sources](lean/vendor/BVA/) retain their [Apache 2.0 license](lean/vendor/BVA/LICENSE).
