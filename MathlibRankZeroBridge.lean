import MathlibMatrixBridge

/-! A first mathematical statement in Mathlib's Matrix notation.
This does not identify the project's rank with Matrix.rank. -/
namespace MDTP.MathlibBridge

variable {m n : Nat} {K : Type} [Lean.Grind.Field K]

theorem custom_rank_zero_iff_matrix_zero
    (A : Matrix (Fin m) (Fin n) K) :
    MDTP.Comparisons.rank (fromMatrix A) = 0 ↔
      A = (0 : Matrix (Fin m) (Fin n) K) := by
  rw [MDTP.Comparisons.zero_rank]
  constructor
  · intro h
    funext i j
    exact congrFun (congrFun h i) j
  · intro h
    subst A
    rfl

end MDTP.MathlibBridge
