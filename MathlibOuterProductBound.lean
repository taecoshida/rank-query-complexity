import MathlibCustomRankBounds

/-! Rank-one upper bound for an actual outer-product matrix.
No claim about Mathlib's Matrix.rank is made here. -/
namespace MDTP.MathlibBridge

variable {m n : Nat} {K : Type} [Lean.Grind.Field K]

def outerMatrix (u : Fin m → K) (v : Fin n → K) :
    Matrix (Fin m) (Fin n) K := fun i j => u i * v j

theorem custom_rank_outer_le_one (u : Fin m → K) (v : Fin n → K) :
    MDTP.Comparisons.rank (fromMatrix (outerMatrix u v)) ≤ 1 := by
  have h : MDTP.Comparisons.Factors 1 (fromMatrix (outerMatrix u v)) := by
    convert (MDTP.Comparisons.Factors.cons u v
      (MDTP.Comparisons.Factors.nil :
        MDTP.Comparisons.Factors 0
          (fun (_ : Fin m) (_ : Fin n) => (0 : K)))) using 1
    funext i j
    simp [outerMatrix, fromMatrix]
    grind
  exact (MDTP.Comparisons.spec _).2 1 h

end MDTP.MathlibBridge
