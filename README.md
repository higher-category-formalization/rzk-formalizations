# Rzk Formalizations

> **Organization Hub & AI Agents**: Part of [`higher-category-formalization`](https://github.com/higher-category-formalization).
> For the cross-repository Bilingual Blueprint, open problems, task queue (GitHub Issues), and LLM orchestration rules, start at [`synthetic-and-analytic-higher-categories`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories) (`AGENTS.md` → `okf/index.md`).

An AI-assisted formalization project for synthetic $(\infty,1)$-category theory
in [Rzk](https://github.com/rzk-lang/rzk). It builds on simplicial homotopy type
theory and develops reusable constructions in higher category theory.

## Formalizations

The [formalization index](FORMALIZATIONS.md) groups the proof files by topic.
Read the [scope of the results](FORMALIZATIONS.md#scope-of-the-results)
before citing a theorem. The Kan extensions use supplied families of cones.
The Quillen A criterion uses internal sections. Their correspondence with
the standard source statements remains open in [the Hub audit](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1387).

- [Functor types and adjunctions](FORMALIZATIONS.md#functor-types-and-adjunctions)
- [Limits and cofinality](FORMALIZATIONS.md#limits-and-cofinality)
- [Kan extensions](FORMALIZATIONS.md#kan-extensions)

## Typechecking

Clone this repository with its submodule and install
[Rzk v0.11.4](https://github.com/rzk-lang/rzk/releases/tag/v0.11.4).

```sh
git clone --recurse-submodules https://github.com/higher-category-formalization/rzk-formalizations.git
cd rzk-formalizations
rzk typecheck
```

For an existing checkout, run `git submodule update --init` before typechecking.
The [sHoTT](https://github.com/rzk-lang/sHoTT) dependency is pinned to a commit
and loaded before the project's modules through [rzk.yaml](rzk.yaml).
[GitHub Actions](https://github.com/higher-category-formalization/rzk-formalizations/actions/workflows/typecheck.yml)
runs the same project typecheck on pushes and pull requests.

## Citation

To cite a formalization, cite *Rzk Formalizations* by Keima Akasaka and include
the full commit SHA of the version used. A permalink to the relevant proof
file or declaration identifies the result precisely. The
[citation metadata](CITATION.cff) provides the repository citation. For a
specific theorem, also cite the mathematical sources given in its proof file.

## Working with AI

Read the [current Hub directives](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/README.md#current-project-goals)
before taking work. Respect the library pause. For each advertised theorem,
check whether a reader can supply every input from the cited source and
recover its conclusion. Report this separately from `rzk typecheck` under
the [independent review protocol](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/okf/automation/adversarial-review.md).

## Contact

For questions about this project, contact Keima Akasaka at
[quasi.cosmoi@gmail.com](mailto:quasi.cosmoi@gmail.com).

## License

Code and documentation authored in this repository are released under the
[MIT License](LICENSE). sHoTT is maintained separately and referenced as a
pinned Git submodule.
