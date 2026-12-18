import Mathlib
import MathlibMatrixBridge

/-! Discovery of mathlib's rank interface and scalar compatibility.
This file makes no assertion that Lean.Grind.Field is Mathlib.Field. -/
#check Matrix.rank
#check Matrix.rank_zero
#check Matrix.rank_one
#check Matrix.rank_mul_le_left
#check Matrix.rank_mul_le_right
#check Matrix.rank_add_le
#check Matrix.rank_eq_finrank_range
#check LinearMap.finrank_range
#check Matrix.mulVec
#check Matrix.toLinearMap
#check Matrix.of
#check Lean.Grind.Field
#check Field

namespace MDTP.MathlibBridge
variable {m n : Nat} {K : Type} [Lean.Grind.Field K]
theorem factors_toMatrix_iff (r : Nat)
    (A : MDTP.Comparisons.Rect m n K) :
    MDTP.Comparisons.Factors r (fromMatrix (toMatrix A)) ↔
      MDTP.Comparisons.Factors r A := Iff.rfl
end MDTP.MathlibBridge
