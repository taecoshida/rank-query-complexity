import Mathlib
import MathlibMatrixBridge

/-! Discovery of mathlib's rank interface and scalar compatibility.
This file makes no assertion that Lean.Grind.Field is Mathlib.Field. -/
#check Matrix.rank
#check LinearMap.finrank_range
#check Matrix.mulVec
#check Lean.Grind.Field
#check Field

namespace MDTP.MathlibBridge
variable {m n : Nat} {K : Type} [Lean.Grind.Field K]
theorem factors_toMatrix_iff (r : Nat)
    (A : MDTP.Comparisons.Rect m n K) :
    MDTP.Comparisons.Factors r (fromMatrix (toMatrix A)) ↔
      MDTP.Comparisons.Factors r A := Iff.rfl
end MDTP.MathlibBridge
