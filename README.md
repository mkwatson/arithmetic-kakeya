# Arithmetic Kakeya below 1.675

**PROVED in Lean.** There is a fixed positive integer $r$ such that for every finite $E\subset\mathbb Z^2$, if each of the maps

$$
(x,y)\longmapsto jx+(1-j)y,\qquad 0\le j<r,\quad j\in\mathbb Z,
$$

takes at most $M$ values on $E$, then the number $D$ of distinct differences $x-y$ satisfies

$$
D^{2849}\le M^{4772},\qquad \beta=\frac{4772}{2849},\qquad
\beta+\frac1{38000}<\frac{67}{40}=1.675.
$$

The proof chooses $r$ before $E$ and $M$. It gives no explicit length. The integer statement includes the zero projection, which cannot increase the maximum. Differences may repeat.

**PROVED in Lean.** Let $m(N,k)$ be the minimum size of a finite set of nonnegative integers containing a $k$-term progression of each step from $1$ through $N$. For some fixed $r>0$ and all $k\ge r$, $N\ge1$,

$$
m(N,k)\ge (2N+1)^{2849/4772}+k-r.
$$

**NUMERICAL.** The projection exponent is about $1.674973675$. The exponent in the progression bound is its reciprocal, about $0.597024308$.

## What the argument does

The [paper (PDF)](KAKEYA.pdf) and [Markdown version](KAKEYA.md) give the proof and the comparison with [Katz and Tao, Theorem 4.1](https://arxiv.org/pdf/math/0102135#page=6) and [Cinna Davis](https://itsdavis.com/solved-conjectures/results/arithmetic-kakeya/strict/). Davis already used near equality, lifting and polynomial interpolation. The [quantitative supplement](https://itsdavis.com/solved-conjectures/results/arithmetic-kakeya/gap/) gives a strict improvement on the cubic root. No priority claim is made here.

* [Arithmetic](KatzTao/Arithmetic.lean) begins with two observations. The [corner estimates](KatzTao/Cuts.lean) and [finite choice of tests](KatzTao/Control.lean) give the initial iteration.
* A [fourth line](KatzTao/Extension.lean) makes one [random shift](KatzTao/Remote.lean) work for several coefficients. [Balance](KatzTao/Balance.lean) keeps track of information lost on conditioning.
* [Newton](KatzTao/Newton.lean) and [Evaluation](KatzTao/Evaluation.lean) recover seven directions from eight evaluations. The last seven evaluations have 34 nonzero summands in total. [Improvement](KatzTao/Improvement.lean) uses this count to improve the exponent.
* [Transfer](KatzTao/Transfer.lean) clears denominators. [Green37](KatzTao/Green37.lean) accounts for the additive term by deleting largest elements.

## Epoch certificate status

**There is no six-line certificate in this work.** [Epoch AI](https://epoch.ai/frontiermath/open-problems/arithmetic-kakeya) asks for a constructible graph and a forcing pair. The inequality beats its score threshold.

**PROVED in Lean.** [Certificate](KatzTao/Certificate.lean) gives two obstructions to encoding equality of the mixed conditioning variable by projection equalities. For a fixed finite label alphabet, three points suffice even with auxiliary vertices. For direct links between corners, twelve points suffice even when the labels can be chosen afterwards.

**CONJECTURAL.** A graph attaining the requested score remains unresolved here. The obstructions concern exact representation of one relation. They do not rule out other constructions. The full arithmetic Kakeya conjecture and [Green's Problem 37](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/37.lean) remain outside the claims.

## Verification

Lean and Mathlib are pinned to 4.35.0. Mathlib is the only direct package dependency. On a Lean build host, run from the project root

```sh
lake exe cache get
lake build
lake env leanchecker -v Solution
```

The five deliberate placeholders in [Challenge](Challenge.lean) are the only occurrences of `sorry` in the Lean sources. [Solution](Solution.lean) imports only the proof library. The [Comparator configuration](comparator.json) selects the following theorems in the `Kakeya` namespace.

| Compared theorem | Proof declaration |
| --- | --- |
| `arithmetic` | `KatzTao.Adv.Path.arithmetic` |
| `newton_bound` | `Green37.newton_bound` |
| `newton_asymptotic` | `Green37.newton_asymptotic` |
| `no_edge_gadget` | `KatzTao.Epoch.no_edge_gadget` |
| `no_direct_links` | `KatzTao.Epoch.no_direct_links` |

The five elaborated signatures and 13 shared definitions matched across separate imports. Each proof uses only `propext`, `Classical.choice` and `Quot.sound`. Nanoda checked 21,008 declarations exported from the five Solution theorems. An independent agent replayed the projection and progression results and supplied the shorter starting argument used here. There has been no human review. See [formalization.yaml](formalization.yaml) for scope and automation.

## Credits and licenses

Mark Watson directed the work. OpenAI Codex developed the argument and Lean proofs with Anthropic Claude coordinating.

The [MIT license](LICENSE) covers original release material. The [C3bRecord entropy and sampling code](https://github.com/Dimweaker/c3b-katz-tao-5435582-2985125/tree/f1fde600a40895638dd1fa5d4051adcf8f8f33b1) retains its [MIT notice](KatzTao/Record/LICENSE). The inherited [KatzTao proof sources](https://github.com/mkwatson/four-slope-below-7-4) and the adapted Formal Conjectures material in Green37 and Challenge retain [Apache 2.0](KatzTao/LICENSE). This edition trims earlier applications and uses the two-reading start.
