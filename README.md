# Kim–Park Conjecture 4.2 on locally colored rooted forests

[![Lean 4 and exact verification](https://github.com/romal200/locally-colored-rooted-forests/actions/workflows/lean.yml/badge.svg)](https://github.com/romal200/locally-colored-rooted-forests/actions/workflows/lean.yml)

A Lean 4 proof of both inequalities in [Conjecture 4.2](https://arxiv.org/pdf/2612.15972v1#page=16) from Eunmi Kim and Seonjeong Park, *Inequalities and asymptotics for locally colored rooted forests and forest-type Fano generalized Bott manifolds* ([arXiv:2612.15972v1](https://arxiv.org/abs/2612.15972v1)).

- [Written proof](PROOF.md) · [11-page PDF](output/pdf/KimPark42.pdf) · [LaTeX](KimPark42.tex)
- [Main Lean theorem](KimPark42.lean) · [Definitions](KimPark42/Colours.lean) · [Formalization](KimPark42/)
- [Lean review and reproduction guide](LEAN-REVIEW.md) · [Local proof replay](verification/replay.txt) · [GitHub Actions](https://github.com/romal200/locally-colored-rooted-forests/actions/workflows/lean.yml)

**Research draft · 14 December 2026.** The formal proof has passed Lean and Nanoda kernel checks. Independent review of the definitions and exposition is welcome.

## Statement

Let $`t_n^{(m)}`$ and $`f_n^{(m)}`$ count locally coloured rooted trees and forests on $`n`$ vertices. At each parent one permutation of the $`m`$ colours acts on all outgoing edges. Different parents may choose their permutations independently. Siblings and forest components are unordered. The empty forest has count one.

For every integer $`m\ge 3`$, the two conclusions of `KimPark.conjecture42` are

- $`t_n^{(m)} < 3 f_{n-1}^{(m)}`$ for every $`n\ge 1`$.
- $`2 f_{n-1}^{(m)} < t_n^{(m)}`$ for every $`n\ge 12`$.

**The uniform threshold is sharp.** The theorem `KimPark.sharpThreshold` verifies these exact counts for three colours.

| Vertices $`n`$ | Forests on $`n-1`$ | Trees on $`n`$ | Trees minus twice the forests |
| ---: | ---: | ---: | ---: |
| 11 | 17,200 | 34,395 | −5 |
| 12 | 61,403 | 123,998 | +1,192 |

[Direct enumeration by adding leaves](verification/graft.txt) reproduces both rows without using counting recurrences to generate the objects.

## Proof in brief

Removing the root gives a multiset of exactly $`m`$ possibly empty forests. This turns the comparison into a question about the same coefficient $`k=n-1`$ in two functions. The finite proof covers degrees 0 through 1023, starting the lower comparison at 11. Monotonicity lets the calculation handle all $`m\ge8`$ between two tables.

For each target degree $`k\ge1024`$, a finite implicit equation built from earlier counts recovers the two counting series through degree $`k`$. The proof follows its selected root on a logarithmic rectangle. The upper and lower values across the cut give a positive term for both differences. An explicit lower bound on that term beats the outer contour error. Strong induction finishes the proof. Sections 6–9 of the [paper](output/pdf/KimPark42.pdf) detail the root selection and contour argument.

## What was checked

| Evidence | Result |
| --- | --- |
| [Fresh Lean build](verification/build.txt) | 37 project modules and 63 axiom reports passed with Lean 4.35.0 and a prebuilt Mathlib checkout. |
| [Proof replay](verification/replay.txt) | Nanoda checked 51,261 declarations without errors. Lean's default kernel also accepted the exported proof. |
| [Arithmetic](verification/arithmetic.txt) | Exact rational checks passed and two different counting algorithms agreed on 14,336 entries. |
| [Direct enumeration](verification/graft.txt) | Adding leaves and identifying local equivalence classes agreed for three and four colours through 12 vertices. |

Both main declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. There are no proof placeholders, project axioms or uses of `native_decide`. The [LaTeX source](KimPark42.tex), [definition of local equivalence](KimPark42/Colours.lean), scripts and logs are included. Run the checks in [the workflow](.github/workflows/lean.yml) or follow the offline instructions in the review guide to regenerate the proof export.

## Scope and attribution

Kim and Park posed the conjecture. OpenAI Codex developed the proof, formalization and manuscript for this project. The result concerns the counting inequalities. The proof uses complex analysis and does not construct the optional combinatorial injections.

The two proof checkers examined the same proof. This draft has not been peer reviewed and makes no priority claim. In particular, feedback on the local colour equivalence, the branch selection in Sections 6–8 and the sign of the contour integral in Section 9 would be valuable.
