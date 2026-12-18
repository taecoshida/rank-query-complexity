import Mathlib
import RankMatrices

/-! First, definition-preserving bridge between the project's functional
rectangular matrices and Mathlib's Matrix type. This file deliberately
does not claim equality of the two rank notions. -/

namespace MDTP.MathlibBridge

variable {m n : Nat} {K : Type} [Lean.Grind.Field K]

def toMatrix (A : MDTP.Comparisons.Rect m n K) :
    Matrix (Fin m) (Fin n) K := A

def fromMatrix (A : Matrix (Fin m) (Fin n) K) :
    MDTP.Comparisons.Rect m n K := A

theorem from_to (A : MDTP.Comparisons.Rect m n K) :
    fromMatrix (toMatrix A) = A := rfl

theorem to_from (A : Matrix (Fin m) (Fin n) K) :
    toMatrix (fromMatrix A) = A := rfl

theorem entry (A : MDTP.Comparisons.Rect m n K) (i : Fin m) (j : Fin n) :
    toMatrix A i j = A i j := rfl

end MDTP.MathlibBridge
