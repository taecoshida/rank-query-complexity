import Comparisons

/-!
EM-009. Actual rectangular matrices over any Lean.Grind.Field.
No diagonal normal form is assumed. Extension by one rank uses two annihilators.
-/
namespace MDTP.Comparisons
open Lean.Grind
variable {K I J P : Type} [Field K] {m n r q k t : Nat}

abbrev Rect (m n : Nat) (K : Type) := Mat (Fin m) (Fin n) K

theorem spec (A : Rect m n K) :
    Factors (rank A) A ∧ ∀ s, Factors s A → rank A ≤ s :=
  rank_spec ⟨_,finite_rows _⟩

theorem zero_rank (A : Rect m n K) :
    rank A = 0 ↔ A = (fun _ _ => 0) := rank_zero_iff ⟨_,finite_rows _⟩

def plus (A B : Mat I J K) : Mat I J K := fun i j => A i j + B i j
def minus (A B : Mat I J K) : Mat I J K := fun i j => A i j - B i j
def outer (x : I → K) (y : J → K) : Mat I J K := fun i j => x i * y j

theorem Factors.add {A B : Mat I J K} (ha : Factors r A) (hb : Factors q B) :
    Factors (q+r) (plus A B) := by
  induction ha with
  | nil =>
    have e : plus (fun _ _ => 0) B = B := by funext; unfold plus; grind
    rw [e]
    exact hb
  | @cons r C x y _ ih =>
    have e : plus (fun i j => x i * y j + C i j) B =
        (fun i j => x i * y j + plus C B i j) := by funext; unfold plus; grind
    rw [e]
    exact .cons x y ih

theorem Factors.neg {A : Mat I J K} (h : Factors r A) :
    Factors r (fun i j => - A i j) := by
  induction h with
  | nil =>
    have e : (fun (_ : I) (_ : J) => -(0 : K)) = (fun _ _ => 0) := by funext; grind
    rw [e]
    exact .nil
  | @cons r C x y _ ih =>
    have e : (fun i j => -(x i * y j + C i j)) =
        (fun i j => (-x i) * y j + - C i j) := by funext; grind
    rw [e]
    exact .cons (fun i => -x i) y ih

theorem rank_minus (A B : Rect m n K) : rank (minus A B) ≤ rank A + rank B := by
  have e : minus A B = plus A (fun i j => - B i j) := by funext; unfold minus plus; grind
  rw [e,Nat.add_comm]
  exact (spec _).2 _ ((spec A).1.add (spec B).1.neg)

theorem rank_plus (A B : Rect m n K) : rank (plus A B) ≤ rank A + rank B := by
  rw [Nat.add_comm]
  exact (spec _).2 _ ((spec A).1.add (spec B).1)

theorem rank_bound (A : Rect m n K) : rank A ≤ min m n := by
  exact Nat.le_min.mpr ⟨(spec _).2 _ (finite_rows _),
    (spec _).2 _ (finite_rows (tr A)).transpose⟩

/-- Split any factorization at a prescribed position. -/
theorem Factors.split {A : Mat I J K} (ha : Factors r A) {s : Nat} (hs : s ≤ r) :
    ∃ B C, Factors s B ∧ Factors (r-s) C ∧ plus B C = A := by
  induction s generalizing r A with
  | zero =>
    exact ⟨fun _ _ => 0,A,.nil,ha,by funext; unfold plus; grind⟩
  | succ s ih =>
    cases ha with
    | nil => omega
    | @cons r C x y hc =>
      obtain ⟨B,D,hb,hd,e⟩ := ih hc (by omega)
      subst C
      refine ⟨fun i j => x i * y j + B i j,D,.cons x y hb,?_,?_⟩
      · simpa using hd
      · funext; unfold plus; grind

/-- General linear functionals. -/
def Dual (L : (I → K) → K) : Prop :=
  ∀ (x y : I → K) (a : K), L (fun i => x i - a * y i) = L x - a * L y

theorem Dual.zero {L : (I → K) → K} (h : Dual L) : L (fun _ => 0) = 0 :=
  Lin.zero (T := fun x (_ : Unit) => L x) (fun x y a _ => h x y a) ()

theorem Dual.addmul {L : (I → K) → K} (h : Dual L) (x y : I → K) (a : K) :
    L (fun i => a * x i + y i) = a * L x + L y :=
  Lin.addmul (T := fun x (_ : Unit) => L x) (fun x y a _ => h x y a) x y a ()

def dot (x y : I → K) : List I → K
  | [] => 0
  | i :: s => x i * y i + dot x y s

theorem dot_lin (x : I → K) (s : List I) : Dual (fun y => dot x y s) := by
  induction s with
  | nil => intro a b c; simp only [dot]; grind
  | cons i s ih =>
    intro a b c
    simp only [dot]
    have he := ih a b c
    grind

theorem dot_comm (x y : I → K) (s : List I) : dot x y s = dot y x s := by
  induction s with
  | nil => rfl
  | cons i s ih => simp only [dot,ih]; grind

def unit [DecidableEq I] (i : I) (k : I) : K := if k = i then 1 else 0

theorem dot_unit [DecidableEq I] (x : I → K) (s : List I) (hs : s.Nodup) (i : I) :
    dot x (unit i) s = if i ∈ s then x i else 0 := by
  induction s with
  | nil => simp [dot]
  | cons k s ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hs
    rw [dot,ih hd]
    by_cases e : k = i
    · subst k
      simp [unit,hn]
      grind
    · have h' : i ≠ k := Ne.symm e
      simp [unit,e,h']
      grind

theorem Factors.generators {A : Mat I J K} (h : Factors r A) :
    ∃ v : Fin r → I → K, ∀ L, Dual L → (∀ a, L (v a) = 0) →
      ∀ j, L (fun i => A i j) = 0 := by
  induction h with
  | nil => exact ⟨Fin.elim0,fun _ hl _ _ => hl.zero⟩
  | @cons r C x y _ ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨Fin.cases x v,?_⟩
    intro L hl h j
    have hz : L x = 0 := by simpa using h 0
    have hh := hv L hl (fun a => by simpa using h a.succ) j
    have he : (fun i => x i * y j + C i j) = (fun i => y j * x i + C i j) := by
      funext; grind
    rw [he,hl.addmul,hz,hh]
    grind

theorem annihilator {A : Mat (Fin m) J K} (h : Factors r A) (hlt : r < m) :
    ∃ L : (Fin m → K) → K, Dual L ∧ (∃ v, L v ≠ 0) ∧
      ∀ j, L (fun i => A i j) = 0 := by
  obtain ⟨v,hv⟩ := h.generators
  let T := fun (x : Fin m → K) (a : Fin r) => dot (v a) x (List.finRange m)
  have ht : Lin T := fun x y c i => dot_lin (v i) _ x y c
  obtain ⟨x,⟨i,hi⟩,hx⟩ := dimension_obstruction T ht hlt
  let L := fun y => dot x y (List.finRange m)
  have hl : Dual L := dot_lin _ _
  refine ⟨L,hl,⟨unit i,?_⟩,hv L hl ?_⟩
  · unfold L
    rw [dot_unit x _ (List.nodup_finRange m),ite_eq_left (List.mem_finRange i)]
    exact hi
  · intro a
    unfold L
    rw [dot_comm]
    exact (congrFun hx a).trans (ht.zero a)

/-- Bring a summand with nonvanishing right evaluation to the front. -/
theorem Factors.pivot {A : Mat I J K} (ha : Factors r A)
    {L : (J → K) → K} (hl : Dual L) {i : I} (hn : L (A i) ≠ 0) :
    ∃ (s : Nat) (x : I → K) (y : J → K) (B : Mat I J K),
      r = s+1 ∧ L y ≠ 0 ∧ Factors s B ∧ A = plus (outer x y) B := by
  induction ha with
  | nil => exact (hn hl.zero).elim
  | @cons r C x y hc ih =>
    by_cases hz : L y = 0
    · have hnc : L (C i) ≠ 0 := by
        intro e
        apply hn
        dsimp only
        rw [hl.addmul,e,hz]
        grind
      obtain ⟨s,u,v,B,hr,hv,hb,he⟩ := ih hnc
      subst C
      refine ⟨s+1,u,v,_,by omega,hv,.cons x y hb,?_⟩
      funext; unfold plus outer; grind
    · exact ⟨r,x,y,C,rfl,hz,hc,rfl⟩

def project (L : (I → K) → K) (x : I → K) : (I → K) → I → K :=
  fun v i => v i - (L v / L x) * x i

theorem project_lin {L : (I → K) → K} (hl : Dual L) (x : I → K) :
    Lin (project L x) := by
  intro v w a i
  simp only [project,hl v w a,Field.div_eq_mul_inv]
  grind

theorem project_kill {L : (I → K) → K} {x : I → K} (hx : L x ≠ 0) (i) :
    project L x x i = 0 := by
  unfold project
  grind

theorem project_fix {L : (I → K) → K} {v : I → K} (hv : L v = 0) (x i) :
    project L x v i = v i := by
  unfold project
  rw [hv,Field.div_eq_mul_inv]
  grind

theorem map_outer (T : (I → K) → P → K) (ht : Lin T)
    (x : I → K) (y : J → K) (B : Mat I J K) :
    rows T (plus (outer x y) B) = plus (outer (T x) y) (rows T B) := by
  funext p j
  unfold rows plus outer
  have e : (fun i => x i * y j + B i j) = (fun i => y j * x i + B i j) := by
    funext; grind
  rw [e,ht.addmul]
  grind

theorem drop_pivot (T : (I → K) → P → K) (ht : Lin T)
    (L : (J → K) → K) (hl : Dual L) (x : I → K) (y : J → K) (hy : L y ≠ 0)
    (B : Mat I J K) (hb : Factors r B) :
    Factors r (changeBoth T (project L y) (plus (outer x y) B)) := by
  have e : changeBoth T (project L y) (plus (outer x y) B) =
      changeBoth T (project L y) B := by
    unfold changeBoth
    rw [map_outer T ht]
    funext p j
    unfold tr rows plus outer
    rw [(project_lin hl y).addmul,project_kill hy]
    grind
  rw [e]
  exact hb.both ht (project_lin hl y)

/-- A rank-one addition increases rank by exactly one if both new
directions are separated from the old ones by linear functionals. -/
theorem rank_bump (A : Rect m n K) {x : Fin m → K} {y : Fin n → K}
    {L : (Fin m → K) → K} {R : (Fin n → K) → K} (hl : Dual L) (hr : Dual R)
    (hx : L x ≠ 0) (hy : R y ≠ 0)
    (hc : ∀ j, L (fun i => A i j) = 0) (ha : ∀ i, R (A i) = 0) :
    rank (plus (outer x y) A) = rank A + 1 := by
  let C := plus (outer x y) A
  have hu : rank C ≤ rank A + 1 := (spec C).2 _ (.cons x y (spec A).1)
  have hn : ∃ i, x i ≠ 0 := by
    apply Classical.byContradiction
    intro h
    have ex : x = (fun _ => 0) := funext fun i =>
      Classical.byContradiction fun hi => h ⟨i,hi⟩
    exact hx (ex ▸ hl.zero)
  obtain ⟨i,hi⟩ := hn
  have hp : R (C i) ≠ 0 := by
    unfold C plus outer
    rw [hr.addmul,ha]
    grind
  obtain ⟨s,u,v,B,hs,hv,hb,e⟩ := (spec C).1.pivot hr hp
  have ht := project_lin hl x
  have hf := drop_pivot (project L x) ht R hr u v hv B hb
  rw [← e] at hf
  have ea : rows (project L x) C = A := by
    unfold C
    rw [map_outer _ ht]
    funext a b
    unfold plus outer rows
    rw [project_kill hx,project_fix (hc b)]
    grind
  have eb : changeBoth (project L x) (project R v) C = A := by
    unfold changeBoth
    rw [ea]
    funext a b
    exact project_fix (ha a) v b
  rw [eb] at hf
  have hle := (spec A).2 s hf
  change rank C = _
  omega

theorem extend_one (A : Rect m n K) (h : rank A < min m n) :
    ∃ x y, rank (plus (outer x y) A) = rank A + 1 := by
  obtain ⟨L,hl,⟨x,hx⟩,hc⟩ := annihilator (spec A).1 (by omega)
  obtain ⟨R,hr,⟨y,hy⟩,ha⟩ := annihilator (spec A).1.transpose (by omega)
  exact ⟨x,y,rank_bump A hl hr hx hy hc ha⟩

#print axioms spec
#print axioms zero_rank
#print axioms rank_minus
#print axioms rank_plus
#print axioms rank_bound
#print axioms Factors.split
#print axioms annihilator
#print axioms drop_pivot
#print axioms rank_bump
#print axioms extend_one
end MDTP.Comparisons
