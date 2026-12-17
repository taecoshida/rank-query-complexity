# Research note: exact adaptive rank classification

AI-assisted research initiated by Tae Coshida. The theorem is formally checked under the hypotheses stated below. The novelty and significance remain under independent review.

## Statement and argument

For a finite field F of cardinality q, an input A ranges over all m-by-n matrices. A scalar query returns the value of an F-affine functional of A, chosen deterministically from previous scalar answers. Let f give an output label depending only on rank. If t is the least attainable positive rank with f(t) different from f(0), the least worst-case number of scalar answers for exact classification is

**mn - t(t-1)/2.**

If f is constant on attainable ranks, zero queries suffice.

Upper bound: maintaining the span of the rows processed so far, one can query the next row modulo the existing span of dimension r with n-r scalar linear answers. These suffice to update the span. Stop when f is constant throughout the remaining feasible rank interval. Until stopping, the largest feasible rank is at least t, so the final t-1 possible row steps save at least 1, 2, ..., t-1 queries relative to entrywise reading; the depth bound follows also for earlier termination. The construction in Lean restricts queries to linear functionals of a single original row.

Lower bound: every nonempty leaf at actual depth at most Q has an affine fiber whose size is divisible by q^(mn-Q) when Q <= mn. Thus the union of leaves with an output different from f(0) has this divisibility. The rank-r population is

N_r = product over 0 <= i < r of (q^m-q^i)(q^n-q^i)/(q^r-q^i).

After removing q^(r(r-1)/2), the quotient is congruent to (-1)^r modulo q. As the first differing rank is t, the size of the union has exact q-divisibility exponent t(t-1)/2. The optimal lower bound follows. The Lean development proves the population recurrence and affine-fiber divisibility rather than postulating them.

## Related work and overlap

- A. Chistopolskaya and V. V. Podolskii, [Parity Decision Tree Complexity is Greater Than Granularity](https://eccc.weizmann.ac.il/report/2018/174/download/), 2018. The binary lower bound is an application of their granularity principle.
- A. A. Sherstov and A. A. Storozhenko, [The Communication Complexity of Approximating Matrix Rank](https://eccc.weizmann.ac.il/report/2024/152/download/), 2024. The exact rank population formula is known; their approximation and promise settings differ.
- C. Rashtchian, D. P. Woodruff and H. Zhu, [Vector-Matrix-Vector Queries for Solving Linear Algebra, Statistics, and Graph Problems](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2020.26), 2020. Related adjacent-rank promise and randomized query models.
- M. Goos, N. Harms and A. Riazanov, [Equality is Far Weaker than Constant-Cost Communication](https://eccc.weizmann.ac.il/report/2025/100/download/), 2025. Related binary RankOne problem; deterministic tree size is distinct from depth.
- C. de Seguins Pazzis, [Large affine spaces of matrices with rank bounded below](https://doi.org/10.1016/j.laa.2012.03.008), 2012. The square nonsingularity lower bound in the applicable regime also follows from affine rank-space bounds.

- A. Bhrushundi, S. Chakraborty and R. Kulkarni, [Property Testing Bounds for Linear and Quadratic Functions via Parity Decision Trees](https://eccc.weizmann.ac.il/report/2013/142/), ECCC TR13-142 (2013; revised 2014), Lemmas 2 and 10–12. Their parity-tree/communication connection and application to nonsingularity give prior asymptotic lower-bound context in the binary case.
- X. Sun and C. Wang, [Randomized Communication Complexity for Linear Algebra Problems over Finite Fields](https://doi.org/10.4230/LIPIcs.STACS.2012.477), STACS 2012, pp. 477–488, Theorem 3 and Fact 5. They prove an order n² log p randomized/quantum communication lower bound for the additive square-matrix singularity problem over F_p and give the rank-population formula. Simulating a scalar-affine query on x+y costs at most two field elements of communication (the query parameters are determined by the transcript). Hence these results already imply an order n² scalar-query lower bound for binary nonsingularity (and prime-field singularity in the corresponding model).

The square nonsingularity case of the formula in this note is n(n+1)/2. The exact deterministic full-domain depth formula for arbitrary rectangular finite-field rank classifiers concerns a different scope from an asymptotic bounded-error communication lower bound; no claim is made that it improves that randomized/quantum result or that it is necessarily new.

These sources establish that major ingredients are known. The exact all-parameter formula was not located in the literature search conducted for this note, which is not proof of novelty. We welcome pointers to prior statements, sharper results, and assessment of whether the combination warrants a short mathematical note.

## Verification and scope

See the [source and reproduction instructions](README.md), with the final declarations in [RankExact.lean](RankExact.lean). Lean 4.37.0 / Std, all 16 modules checked, no sorryAx. The result concerns deterministic exact full-domain scalar affine queries, not randomized or approximate/promise problems, vector-response questions or computational time. The formalization uses an explicit finite field enumeration and a proved column-rank equivalent, not Mathlib Matrix.rank.

## Subsequent AI-assisted review (2026-12-17)

The project coordinator received separate Grok and Claude review reports. Both found no counterexample within the checked scope. Grok reconstructed the upper and lower arguments without rebuilding Lean. Claude reported a fresh Lean 4.37.0 build and independent optimal-depth tests for small matrices over F₂/F₃; the 3×3 binary case was checked only for the six-query upper bound by exhaustive computation, not for the lower bound. The review reports are not accompanied here by independently archived raw build logs, test scripts or immutable reviewed commit identifiers. They are reported AI-assisted reproduction evidence, not a human peer review or confirmation of novelty. The two newly cited references above were checked against their original papers.
