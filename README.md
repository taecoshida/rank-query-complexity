# Exact deterministic adaptive scalar-query complexity of rank classifiers

AI-assisted mathematical research initiated by Tae Coshida. This public research note is provided for inspection; it is not peer reviewed and makes no claim of priority. See [Research note](RESEARCH_NOTE.md) for the proof outline and related literature.

Formalization: Lean v4.37.0, Std only. All modules use ordinary Lean definitions
and field laws rather than assuming matrix rank axioms, affine-fiber cardinalities,
rank-stratum cardinalities or a query-complexity formula.

## Main result

Let K be a finite field, m,n natural dimensions, and f a possibly multivalued
function of rank. Suppose 0<t≤min(m,n), f(r)=f(0) whenever r<t, and f(t)≠f(0).
In the exact deterministic adaptive scalar-affine linear query model on all
m-by-n matrices over K, the optimal worst-case number of scalar answers equals

    m*n - tri(t),    2*tri(t) = t*(t-1).

The key declaration is **MDTP.Adaptive.adaptive_exact** in RankExact.lean.
Its upper half constructs a tree valid for all branches (even transcripts no
input attains), with all actual path costs and syntactic depth bounded by the
budget. Its lower half quantifies over every scalar-affine query tree computing
f(rank A) correctly on every A and whose actual costs are uniformly bounded by
Q; it proves the stated budget is at most Q.

The theorem is stated for [Lean.Grind.Field K] and an explicit exhaustive
duplicate-free finite listing e of K (Enumeration K); this is not an unproved
cardinality formula. The rank of an actual Fin m → Fin n → K matrix is the
minimum number of outer-product summands, proved equal to the usual column
rank through an independent basis of actual columns in ColumnRank.lean.

**MDTP.Adaptive.adaptive_upper** (RankUpper.lean) is stronger in its choice
of queries: every scalar query is homogeneous linear in one row of the
original input (a row-supported, hence rank-at-most-one, coefficient matrix
in standard coordinates). The upper bound works over any field with no finite
listing needed. **constant_classifier_zero** (RankExact.lean) separately proves
the constant-on-attainable-ranks case by a zero-query leaf. **AdaptiveRank.tri_formula**
proves the triangular-number identity above.

## Proof architecture and audit

- Comparisons, RankMatrices, ColumnRank: actual rank and column span theory.
- RankElimination: rank_eliminate, zero_first_row, zero_width,
  zero_height. The first-row pivot uses field elimination, with no normal-form
  assumption. shrink_lin proves the residual coordinate transform linear.
- Decision, Batch, RankUpper: actual inductive dependent-answer decision trees,
  exact run and scalar cost semantics, branching only on answers. solve_correct,
  solve_valid, solve_depth and adaptive_upper are separate checks.
- Flatten: explicit mutually inverse matrix/vector reindexing, unflatten_tree_valid
  proves the upper model is included in the lower model.
- FiniteGeometry, AffineFiber, TreeDivisibility: exhaustive finite enumeration,
  affine fibers using exact parametrizations, and accepting-set divisibility
  q^(mn-Q) for deterministic scalar-affine trees. See README_lower.md.
- SpanEnumeration, MatrixEnumeration: exact cardinalities of spans and
  rank strata from first principles via appending a column.
- AdaptiveRank, RankCountArithmetic: divisibility arithmetic and exact
  q-adic leading factor of the first differing rank stratum; count_lower
  proves the lower budget conditional only on the already-established
  raw recurrence and accepting-set divisibility.
- RankExact: flat_rank_count transports enumeration, adaptive_lower
  combines the pieces, and adaptive_exact is the unconditional combined
  existence/optimality statement under the explicit field/domain hypotheses.

## Reproduction

Use Lean 4.37.0 (Std is distributed with Lean). In PowerShell, from the folder
containing this README:

    ./build.ps1 -Lean C:/path/to/lean.exe

The script compiles all 16 source modules in dependency order with
warnings-as-errors and local outputs under .build/. It records actual
version, per-module exit status, and #print axioms output in build.log.
The older lower-stage build is preserved separately when available. Portable
proof source files and the logs suffice; .build is generated and dispensable.

The main adaptive_exact, adaptive_lower, adaptive_upper,
constant_classifier_zero and column_basis declarations audit to standard
Lean axioms [propext, Classical.choice, Quot.sound], with no sorryAx. The
pivot selector is noncomputable Classical.choose, but is a fixed function of
the queried coordinates; a concrete exhaustive finite-field/pivot-column scan
implements the selection without extra input queries.

## Scope

Full-domain, exact deterministic decision trees only. The lower bound includes
all affine scalar questions, and the constructive upper uses row-supported
linear ones, so it also establishes the exact optimum for the homogeneous
linear subclass. No claim here about nonlinear queries, randomized/approximate
algorithms, quantum models, low-rank promise domains or computational time
between queries. No Mathlib Matrix.rank interoperability or executable binary
algorithm is claimed. No academic novelty conclusion is implied by the
mathematical proof alone.
