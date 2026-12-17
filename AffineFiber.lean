import FiniteGeometry

namespace MDTP.Lower
open Lean.Grind MDTP.Decision
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {n : Nat}

def zeroVec (K : Type) [Zero K] (n : Nat) : Vec K n := fun _ => 0
def combine (x y : Vec K n) (a : K) : Vec K n := fun i => x i + a*y i

def Affine (f : Vec K n → K) : Prop :=
  ∀ x y a, f (combine x y a) = f x + a*(f y-f (zeroVec K n))

def unitVec (i : Fin n) : Vec K n := fun j => if j=i then 1 else 0

theorem affine_constant (f : Vec K n → K) (h : Affine f)
    (hu : ∀ i, f (unitVec i) = f (zeroVec K n)) :
    ∀ x, f x = f (zeroVec K n) := by
  have aux : ∀ (is : List (Fin n)) (x : Vec K n),
      (∀ i, i ∉ is → x i=0) → f x=f (zeroVec K n) := by
    intro is
    induction is with
    | nil =>
      intro x hx
      have e : x = zeroVec K n := by funext i; exact hx i (by simp)
      rw [e]
    | cons i is ih =>
      intro x hx
      let y : Vec K n := fun j => if j=i then 0 else x j
      have hy : ∀ j, j ∉ is → y j=0 := by
        intro j hj
        by_cases he : j=i
        · simp [y,he]
        · simp [y,he,hx j (by simp [he,hj])]
      have e : x = combine y (unitVec i) (x i) := by
        funext j
        by_cases hj : j=i
        · simp [combine,unitVec,y,hj]
          grind
        · simp [combine,unitVec,y,hj]
          grind
      have hc := h y (unitVec i) (x i)
      rw [← e, hu i, ih y hy] at hc
      grind
  intro x
  exact aux (List.finRange n) x (fun i h => (h (List.mem_finRange i)).elim)

def swap0 (i j : Fin (n+1)) : Fin (n+1) :=
  if j=0 then i else if j=i then 0 else j

@[simp] theorem swap0_zero (i : Fin (n+1)) : swap0 i 0 = i := by simp [swap0]
@[simp] theorem swap0_self (i : Fin (n+1)) : swap0 i i = 0 := by
  by_cases h : i=0 <;> simp [swap0,h]
theorem swap0_invol (i j : Fin (n+1)) : swap0 i (swap0 i j) = j := by
  by_cases h : j=0
  · simp [h]
  by_cases g : j=i
  · simp [g]
  · simp [swap0,h,g]

def reordered (i : Fin (n+1)) (a : K) (v : Vec K n) : Vec K (n+1) :=
  fun j => vecCons a v (swap0 i j)

@[simp] theorem reorder_pivot (i : Fin (n+1)) (a : K) (v : Vec K n) :
    reordered i a v i = a := by simp [reordered]
@[simp] theorem reorder_rest (i : Fin (n+1)) (a : K) (v : Vec K n) (j : Fin n) :
    reordered i a v (swap0 i j.succ) = v j := by simp [reordered,swap0_invol]

theorem reorder_eta (i : Fin (n+1)) (x : Vec K (n+1)) :
    reordered i (x i) (fun j => x (swap0 i j.succ)) = x := by
  funext j
  have h := congrFun (vecCons_eta (fun k => x (swap0 i k))) (swap0 i j)
  simpa [reordered,swap0_invol] using h

theorem reorder_split (i : Fin (n+1)) (a : K) (v : Vec K n) :
    reordered i a v = combine (reordered i 0 v) (unitVec i) a := by
  funext j
  by_cases h : j=i
  · subst j
    simp [combine,unitVec]
    grind
  · have hj : swap0 i j ≠ 0 := by
      intro hz
      have hh := swap0_invol i j
      rw [hz,swap0_zero] at hh
      exact h hh.symm
    have zz : ((swap0 i j).pred hj).succ = swap0 i j := Fin.succ_pred _ _
    change vecCons a v (swap0 i j) = vecCons 0 v (swap0 i j) + a * (if j=i then 1 else 0)
    rw [ite_eq_right h, ← zz, vecCons_succ, vecCons_succ]
    grind

theorem base_combine (i : Fin (n+1)) (x y : Vec K n) (a : K) :
    reordered i 0 (combine x y a) =
       combine (reordered i 0 x) (reordered i 0 y) a := by
  funext j
  unfold reordered combine
  cases h : swap0 i j using Fin.cases
  · simp [h]
    grind
  · simp [h]

theorem base_zero (i : Fin (n+1)) :
    reordered i (0:K) (zeroVec K n) = zeroVec K (n+1) := by
  funext j
  unfold reordered zeroVec
  cases swap0 i j using Fin.cases <;> simp

def coeff (f : Vec K (n+1) → K) (i : Fin (n+1)) : K :=
  f (unitVec i)-f (zeroVec K (n+1))

def param (f : Vec K (n+1) → K) (i : Fin (n+1)) (b : K) (v : Vec K n) :
    Vec K (n+1) := reordered i ((b-f (reordered i 0 v))/coeff f i) v

theorem param_answer {f : Vec K (n+1) → K} (hf : Affine f) (i : Fin (n+1))
    (hc : coeff f i ≠ 0) (b : K) (v : Vec K n) :
    f (param f i b v)=b := by
  unfold param
  rw [reorder_split,hf]
  change f (reordered i 0 v)+(b-f (reordered i 0 v))/coeff f i * coeff f i=b
  grind

theorem param_surj {f : Vec K (n+1) → K} (hf : Affine f) (i : Fin (n+1))
    (hc : coeff f i ≠ 0) (x : Vec K (n+1)) :
    param f i (f x) (fun j => x (swap0 i j.succ)) = x := by
  let v : Vec K n := fun j => x (swap0 i j.succ)
  have he : x = reordered i (x i) v := (reorder_eta i x).symm
  have hr := congrArg f (he.trans (reorder_split i (x i) v))
  rw [hf] at hr
  change f x = f (reordered i 0 v) + (x i)*(coeff f i) at hr
  have eq : (f x-f (reordered i 0 v))/coeff f i = x i := by grind
  unfold param
  change reordered i _ v=x
  rw [eq,← he]

theorem param_inj {f : Vec K (n+1) → K} (i : Fin (n+1)) {b c : K}
    {x y : Vec K n} (h : param f i b x = param f i c y) : x=y := by
  funext j
  have e := congrFun h (swap0 i j.succ)
  simpa [param] using e

theorem param_affine {f : Vec K (n+1) → K} (hf : Affine f) (i : Fin (n+1))
    (_hc : coeff f i ≠ 0) (b : K) (g : Vec K (n+1) → K) (hg : Affine g) :
    Affine (fun v => g (param f i b v)) := by
  -- express g(param b v) as g(base v) plus scalar * coefficient
  have ge (v : Vec K n) :
      g (param f i b v) =
        g (reordered i 0 v)+((b-f (reordered i 0 v))/coeff f i)*(coeff g i) := by
    unfold param
    rw [reorder_split,hg]
    rfl
  intro x y a
  simp only [ge,base_combine,base_zero]
  rw [hf,hg]
  grind

#print axioms affine_constant
#print axioms param_answer
#print axioms param_surj
#print axioms param_inj
#print axioms param_affine
end MDTP.Lower
