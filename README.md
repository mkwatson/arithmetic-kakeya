# Arithmetic Kakeya below 1.675

We prove that some fixed integer $r>0$ has the following property. If $E\subset\mathbb Z^2$ is finite and each map
$$
(x,y)\longmapsto jx+(1-j)y,\qquad j=0,\ldots,r-1,
$$
takes at most $M$ values on $E$, then the number $D$ of distinct differences $x-y$ satisfies
$$
D^{2849}\le M^{4772},\qquad
\frac{4772}{2849}+\frac1{38000}<\frac{67}{40}.
$$
Differences may repeat. The Lean statement includes the zero projection, which cannot raise the maximum.

Let $m(N,k)$ be the least size of a finite set of nonnegative integers containing a $k$-term progression of each step $1,\ldots,N$. For some fixed $r>0$, all $k\ge r$ and $N\ge1$, we obtain
$$
m(N,k)\ge (2N+1)^{2849/4772}+k-r.
$$
The exponents are about $1.674973675$ and $0.597024308$, respectively. The proof gives no explicit $r$.

The [paper](KAKEYA.pdf) builds on Katz and Tao's corner argument and Cinna Davis's use of near equality and interpolation. Davis's supplement already improves strictly on the cubic root. We claim no priority.

The exponent clears [Epoch AI's threshold](https://epoch.ai/frontiermath/open-problems/arithmetic-kakeya). We have no six-line graph certificate. Theorems 3 and 4 obstruct only exact encoding of the mixed conditioning variable by projection equalities. Other constructions remain possible, and both the full arithmetic Kakeya conjecture and Green's Problem 37 remain open here.

## Verification

With Lean and Mathlib 4.35.0, run

```sh
lake exe cache get
lake build
lake env leanchecker -v KatzTao Solution
```

[Solution](Solution.lean) proves the five statements in `Challenge.lean` independently. The five placeholders there are the only uses of `sorry`. The [formalization record](formalization.yaml) gives the comparison and the independent agent's replay. There has been no human review.

## Credits and license

Mark Watson directed the work. OpenAI Codex developed the argument and Lean proofs, with Anthropic Claude coordinating.

Original material is [MIT licensed](LICENSE). The C3bRecord entropy and sampling code retains its [MIT notice](KatzTao/Record/LICENSE). The inherited KatzTao proofs and the adaptations from Formal Conjectures in Green37 and Challenge retain [Apache 2.0](KatzTao/LICENSE).
