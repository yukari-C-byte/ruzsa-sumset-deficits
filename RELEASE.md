# On a Conjecture of Ruzsa on Sumset Deficits (v1.0.0)

**Discovery Lab · Research manuscript v1.0.0 · 13 December 2026**

We prove Ruzsa's 2008 Conjecture 4.1 for finite subsets of arbitrary abelian groups. For a nonempty set $A$, write $k=|A|$, $D=|A-A|$ and $\Delta_+=k(k+1)/2-|A+A|$. Theorem 1 gives $D\Delta_+^2\ge 13k^5/512$ when $D\le k^2/64$, so the same $c=1/64$ works in both places in the conjecture.

The finite bound works for $D\le\theta k^2$ with any fixed $0<\theta<1/2$. An integer example rules out the endpoint. For a common $V>0$ satisfying $\mathcal E(B)\ge |B|^4/V$ on every nonempty subset $B\subseteq A$, Theorem 4 gives rounded bounds for both deficits. When $k\to\infty$ and $V=o(k^2)$, multiplying the sum and difference deficits by $\sqrt V/k^{5/2}$ gives lower limits of at least $2/5$ and $4/5$, respectively.

The accompanying Lean 4.19.0 project includes the proofs, corollaries, three counterexamples and applications to injective homomorphisms and nonsingular integer matrices. The historical results cited in the paper were not rederived in Lean. The comparison with Horváth and Ruzsa assumes their recurrence explicitly. The main results are independent of this comparison.

Codex developed the proofs and formalization and conducted internal reviews. ChatGPT helped coordinate the research and reviewed the formalization report. The human project lead supervised the work. The paper awaits human peer review.

Use `SHA256SUMS-release.txt` to check `ruzsa-sumset-deficits.pdf`, `ruzsa-sumset-deficits-v1.0.0.zip` and `SHA256SUMS`. The last file covers the other files in the project. The archive contains `STATUS.md` for the theorem map and `REPRODUCE.md` for the build and audit. Obtain Lean and its external dependencies separately.

The paper and documentation are under CC BY 4.0. Code and configuration are under Apache-2.0. See `LICENSE.md` for scope and third-party notices.
