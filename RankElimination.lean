import RankMatrices

namespace MDTP.Adaptive
open MDTP.Comparisons Lean.Grind
variable {K : Type} [Field K]

def swap0 {n : Nat} (p j : Fin (n+1)) : Fin (n+1) :=
  if j=0 then p else if j=p then 0 else j

@[simp] theorem swap0_zero {n : Nat} (p : Fin (n+1)) : swap0 p 0 = p := by simp [swap0]

theorem swap0_inv {n : Nat} (p j : Fin (n+1)) : swap0 p (swap0 p j) = j := by
  by_cases h : p = 0
  · subst p; by_cases g : j=0 <;> simp [swap0,g]
  · by_cases g : j=0
    · subst j; simp [swap0,h]
    · by_cases e : j=p
      · subst j; simp [swap0,h]
      · simp [swap0,g,e]

theorem swap0_p {n : Nat} (p : Fin (n+1)) : swap0 p p = 0 := by
  simpa using swap0_inv p 0

def deleteTop {m n : Nat} (A : Rect (m+1) n K) : Rect m n K :=
  fun i j => A i.succ j

def addTopZero {m n : Nat} (A : Rect m n K) : Rect (m+1) n K := Fin.cases (fun _=>0) A

theorem tail_rank_le {m n : Nat} (A : Rect (m+1) n K) : rank (deleteTop A) ≤ rank A := by
  exact (spec _).2 _ ((spec A).1.map (T := fun (x : Fin (m+1) → K) (i : Fin m) => x i.succ) (by intro x y a i; rfl))

theorem topzero_rank_le {m n : Nat} (A : Rect m n K) : rank (addTopZero A) ≤ rank A := by
  apply (spec _).2
  have h : Lin (fun (x : Fin m → K) => Fin.cases 0 x) := by
    intro x y a j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp; grind
    · simp
  have e : rows (fun (x : Fin m → K) => Fin.cases 0 x) A = addTopZero A := by
    funext i j
    refine Fin.cases ?_ (fun k => ?_) i <;> rfl
  rw [← e]
  exact (spec A).1.map h

theorem topzero_rank {m n : Nat} (A : Rect m n K) : rank (addTopZero A) = rank A := by
  apply Nat.le_antisymm (topzero_rank_le A)
  have h := tail_rank_le (addTopZero A)
  have e : deleteTop (addTopZero A) = A := by funext i j; rfl
  rwa [e] at h

def liftCol {m n : Nat} (p : Fin (n+1)) (A : Rect m n K) : Rect m (n+1) K :=
  fun i j => Fin.cases 0 (A i) (swap0 p j)

def dropCol {m n : Nat} (p : Fin (n+1)) (A : Rect m (n+1) K) : Rect m n K :=
  fun i j => A i (swap0 p j.succ)

theorem lift_rank_le {m n : Nat} (p : Fin (n+1)) (A : Rect m n K) :
    rank (liftCol p A) ≤ rank A := by
  have h : Lin (fun (x : Fin n → K) j => Fin.cases 0 x (swap0 p j)) := by
    intro x y a j
    change Fin.cases 0 (fun i => x i - a * y i) (swap0 p j) = Fin.cases 0 x (swap0 p j) - a * Fin.cases 0 y (swap0 p j)
    generalize swap0 p j = k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp; grind
    · simp
  apply (spec _).2
  exact (((spec A).1.transpose).map h).transpose

theorem drop_rank_le {m n : Nat} (p : Fin (n+1)) (A : Rect m (n+1) K) :
    rank (dropCol p A) ≤ rank A := by
  apply (spec _).2
  exact (((spec A).1.transpose).map (T := fun (x : Fin (n+1) → K) (j : Fin n) => x (swap0 p j.succ)) (by intro x y a j; rfl)).transpose

theorem lift_rank {m n : Nat} (p : Fin (n+1)) (A : Rect m n K) :
    rank (liftCol p A) = rank A := by
  apply Nat.le_antisymm (lift_rank_le p A)
  have h := drop_rank_le p (liftCol p A)
  have e : dropCol p (liftCol p A) = A := by
    funext i j
    simp [dropCol,liftCol,swap0_inv]
  rwa [e] at h

theorem zero_first_row {m n : Nat} (A : Rect (m+1) n K) (h : A 0 = fun _ => 0) :
    rank A = rank (deleteTop A) := by
  have e : addTopZero (deleteTop A) = A := by
    funext i j
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [addTopZero,h]
    · simp [addTopZero,deleteTop]
  calc
    rank A = rank (addTopZero (deleteTop A)) := congrArg rank e.symm
    _ = rank (deleteTop A) := topzero_rank _

def shrink {n : Nat} (p : Fin (n+1)) (v : Fin (n+1) → K) (x : Fin (n+1) → K) :
    Fin n → K := fun j => project (fun w => w p) v x (swap0 p j.succ)

theorem shrink_lin {n : Nat} (p : Fin (n+1)) (v : Fin (n+1) → K) :
    Lin (shrink p v) := by
  intro x y a j
  exact (project_lin (L := fun w => w p) (by intro x y a; rfl) v) x y a (swap0 p j.succ)

def eliminate {m n : Nat} (A : Rect (m+1) (n+1) K) (p : Fin (n+1)) : Rect m n K :=
  fun i => shrink p (A 0) (A i.succ)

theorem lift_shrink {n : Nat} (p : Fin (n+1)) (x v : Fin (n+1) → K) (hv : v p ≠ 0) (j : Fin (n+1)) :
    Fin.cases 0 (shrink p v x) (swap0 p j) = project (fun w => w p) v x j := by
  have h : j = swap0 p (swap0 p j) := (swap0_inv p j).symm
  conv => rhs; rw [h]
  refine Fin.cases ?_ (fun k => ?_) (swap0 p j)
  · simp only [swap0_zero,Fin.cases_zero]
    unfold project
    grind
  · rfl

theorem rank_eliminate {m n : Nat} (A : Rect (m+1) (n+1) K)
    (p : Fin (n+1)) (h : A 0 p ≠ 0) :
    rank A = rank (eliminate A p) + 1 := by
  let B := eliminate A p
  let E := addTopZero (liftCol p B)
  let x : Fin (m+1) → K := fun i => A i p / A 0 p
  let y := A 0
  have he : ∀ i j, E i j = project (fun w => w p) y (A i) j := by
    intro i j
    refine Fin.cases (motive := fun i => E i j = project (fun w => w p) y (A i) j) ?_ (fun k => ?_) i
    · change 0 = project (fun w => w p) y y j
      exact (project_kill h j).symm
    · exact lift_shrink p (A k.succ) y h j
  have eq : plus (outer x y) E = A := by
    funext i j
    unfold plus outer
    rw [he]
    unfold x project
    grind
  have res := rank_bump E (x := x) (y := y)
    (L := fun v => v 0) (R := fun w => w p)
    (by intro x y a; rfl) (by intro x y a; rfl)
    (by unfold x; grind) h
    (by intro j; rfl)
    (by intro i; rw [he]; unfold project; grind)
  rw [eq] at res
  unfold E B at res
  rw [topzero_rank,lift_rank] at res
  exact res

theorem zero_width {m : Nat} (A : Rect m 0 K) : rank A = 0 := by
  apply (zero_rank A).2
  funext i j
  exact Fin.elim0 j

theorem zero_height {n : Nat} (A : Rect 0 n K) : rank A = 0 := by
  apply (zero_rank A).2
  funext i j
  exact Fin.elim0 i

#print axioms rank_eliminate
#print axioms zero_first_row
#print axioms zero_width
#print axioms zero_height
end MDTP.Adaptive



