# On a Conjecture of Ruzsa on Sumset Deficits

**Discovery Lab** · Research manuscript · [v1.0.1](https://github.com/yukari-C-byte/ruzsa-sumset-deficits/releases/tag/v1.0.1) · 16 December 2026

[Download PDF](https://github.com/yukari-C-byte/ruzsa-sumset-deficits/releases/download/v1.0.1/ruzsa-sumset-deficits.pdf) · [Complete source ZIP](https://github.com/yukari-C-byte/ruzsa-sumset-deficits/releases/download/v1.0.1/ruzsa-sumset-deficits-v1.0.1.zip) · [Checksums](https://github.com/yukari-C-byte/ruzsa-sumset-deficits/releases/download/v1.0.1/SHA256SUMS-release.txt)

[Paper (PDF)](paper/ruzsa-sumset-deficits.pdf) · [LaTeX](paper/main.tex) · [Theorems in Lean](STATUS.md) · [Reproduce the checks](REPRODUCE.md) · [Citation](CITATION.md)

## The question

If almost all unordered pairs from a finite set have distinct sums, how small can the difference set be?

Let $A$ be a finite nonempty set in an abelian group. Put $k=|A|$, $S=|A+A|$ and $D=|A-A|$. The **sum deficit** counts how many sums are lost to repetitions among the unordered pairs, including pairs with equal entries. Differences are taken in both directions, including zero.

```math
\Delta_+=\frac{k(k+1)}{2}-S,\qquad \Delta_-=k(k-1)+1-D.
```

[Ruzsa's Conjecture 4.1](https://annales-math.elte.hu/annales51-2008/Annales_Universitatis_Scientiarum_Budapestinensis_de_Rolando_Eotvos_nominatae_Sectio_Mathematica_2008_TOMUS_LI.pdf#page=34) asks for a single absolute constant $c>0$ such that

```math
D<ck^2\quad\Longrightarrow\quad D\Delta_+^2\ge ck^5.
```

**Theorem 1 gives $c=1/64$.** In fact, $D\le k^2/64$ implies $D\Delta_+^2\ge 13k^5/512$. For every $k\ge 2$, the finite bound is

```math
(D-1)\Delta_+^2\ge
\frac{\bigl(\max\{k(k-1)-2(D-1),0\}\bigr)^3}{9(k-1)}.
```

For every fixed $0<\theta<1/2$, this gives $D\Delta_+^2\gg_\theta k^5$ when $D\le\theta k^2$. The coefficient may depend on $\theta$. The integer example on page 2 rules out the endpoint even with $D<k^2/2$.

## From a single deletion to both deficits

Deleting $x$ reduces the sum deficit by the number of partners $v$ for which $x+v$ has another unordered representation. Lemma 2 counts partners shared by different elements. This controls additive energy by the deletion costs and lets us find a suitable point to delete at each step.

**Theorem 4** gives separate rounded bounds for the two deficits. It assumes that one $V>0$ satisfies $\mathcal E(B)\ge |B|^4/V$ for every nonempty $B\subseteq A$, where $\mathcal E$ counts ordered additive quadruples. One can take $V=\min(S,D)$. A bound for $A$ alone does not suffice. When $k\to\infty$ and $V=o(k^2)$, the theorem gives

```math
\liminf\frac{\Delta_+\sqrt V}{k^{5/2}}\ge\frac25,\qquad
\liminf\frac{\Delta_-\sqrt V}{k^{5/2}}\ge\frac45.
```

The paper also treats sums of two injective homomorphic images of a Cartesian power, including the case of nonsingular integer matrices. The optimal constants and Ruzsa's separate Conjecture 1.3 are outside the conclusions of the paper.

## Checking the results

[`Ruzsa.ruzsa_2008`](Ruzsa/Statement.lean) fixes the same constant before quantifying over all abelian groups and finite sets. [`Ruzsa.finite_set_bound`](Ruzsa/Statement.lean) expands the finite inequality in terms of ordinary set operations. The [statement map](STATUS.md) covers the other results, including all three counterexamples and the applications.

With Lean 4.19.0 and the [pinned dependencies](lake-manifest.json) prepared, run these commands at the repository root.

```sh
lake build Ruzsa
lake env lean -j1 -s 65536 -DwarningAsError=true Audit.lean
```

The [reproduction guide](REPRODUCE.md) includes installation, the separate clean build, [axiom report](evidence/audit.txt), finite tests and PDF build. The comparison with Horváth and Ruzsa assumes their recurrence explicitly. Neither main theorem uses it. The cited historical results have not been formalized here.

## Research and review

Under human supervision, Codex developed the proofs and Lean formalization, wrote the manuscript and verification programs, and conducted internal reviews. ChatGPT reviewed the formalization report. The manuscript has not undergone formal human peer review.

[Contributions and sources](CREDITS.md) · [Bibliography](paper/references.bib) · [Version record](VERSION.json) · [Licenses](LICENSE.md)
