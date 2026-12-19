import MathlibRankZeroBridge

/-! Existing rank inequalities transported to Mathlib Matrix notation.
These statements concern the custom rank, not Mathlib's Matrix.rank. -/
namespace MDTP.MathlibBridge

variable {m n : Nat} {K : Type} [Lean.Grind.Field K]

theorem custom_rank_le_dimensions
    (A : Matrix (Fin m) (Fin n) K) :
    MDTP.Comparisons.rank (fromMatrix A) ≤ min m n :=
  MDTP.Comparisons.rank_bound (fromMatrix A)

theorem custom_rank_subadditive
    (A B : Matrix (Fin m) (Fin n) K) :
    MDTP.Comparisons.rank (fromMatrix (A + B)) ≤
      MDTP.Comparisons.rank (fromMatrix A) +
      MDTP.Comparisons.rank (fromMatrix B) := by
  have h := MDTP.Comparisons.rank_plus (fromMatrix A) (fromMatrix B)
  have he : fromMatrix (A + B) = MDTP.Comparisons.plus (fromMatrix A) (fromMatrix B) := by
    funext i j
    rfl
  rw [he]
  exact h

end MDTP.MathlibBridge
