import Std
/-!
MDTP EM-005 (B2), with auxiliary results for EM-004 and EM-009.
Lean 4.37.0, Std only. The coefficient type is any Lean.Grind.Field.
Matrices are functions. Rank is the least number of outer products.
The index type Option I adds the distinguished row (or column) none.
-/
namespace MDTP.Comparisons
open Lean.Grind

variable {K I J P Q E F : Type} [Field K]
variable {m n q : Nat}

abbrev Mat (I J K : Type) := I → J → K

/-- A sum of exactly r outer products. Zero summands are permitted. -/
inductive Factors : Nat → Mat I J K → Prop where
  | nil : Factors 0 (fun _ _ => 0)
  | cons {r A} (x : I → K) (y : J → K) (h : Factors r A) :
      Factors (r+1) (fun i j => x i * y j + A i j)

theorem minimum_nat (p : Nat → Prop) (h : ∃ r, p r) :
    ∃ r, p r ∧ ∀ s, p s → r ≤ s := by
  obtain ⟨r,hr⟩ := h
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases hs : ∃ s, p s ∧ s < r
    · obtain ⟨s,hps,hlt⟩ := hs
      exact ih s hlt hps
    · refine ⟨r,hr,fun s hps => ?_⟩
      exact Nat.le_of_not_lt fun hlt => hs ⟨s,hps,hlt⟩

def FinRank (A : Mat I J K) := ∃ r, Factors r A

/-- The default is used only outside finite rank. -/
noncomputable def rank (A : Mat I J K) : Nat := by
  classical
  exact if h : FinRank A then Classical.choose (minimum_nat (fun r => Factors r A) h) else 0

theorem rank_spec {A : Mat I J K} (h : FinRank A) :
    Factors (rank A) A ∧ ∀ s, Factors s A → rank A ≤ s := by
  unfold rank
  rw [dite_eq_left h]
  exact Classical.choose_spec (minimum_nat (fun r => Factors r A) h)

theorem row_cover (xs : List I) (A : Mat I J K)
    (h : ∀ i, i ∉ xs → ∀ j, A i j = 0) : Factors xs.length A := by
  classical
  induction xs generalizing A with
  | nil =>
    have ez : A = (fun _ _ => 0) := by funext i j; exact h i (by simp) j
    rw [ez]
    exact .nil
  | cons k xs ih =>
    let R : Mat I J K := fun i j => if i = k then 0 else A i j
    let x : I → K := fun i => if i = k then 1 else 0
    have hr : Factors xs.length R := by
      apply ih
      intro i hi j
      by_cases e : i = k
      · simp [R,e]
      · simp [R,e,h i (by simp [e,hi]) j]
    have ea : (fun i j => x i * A k j + R i j) = A := by
      funext i j
      by_cases e : i = k <;> simp [R,x,e] <;> grind
    rw [← ea]
    exact .cons x (A k) hr

theorem finite_rows (A : Mat (Fin m) J K) : Factors m A := by
  simpa using row_cover (List.finRange m) A (fun i h => (h (List.mem_finRange i)).elim)

theorem rank_zero_iff {A : Mat I J K} (h : FinRank A) :
    rank A = 0 ↔ A = (fun _ _ => 0) := by
  constructor
  · intro e
    have hA := (rank_spec h).1
    rw [e] at hA
    cases hA
    rfl
  · intro e
    subst A
    exact Nat.eq_zero_of_le_zero ((rank_spec h).2 0 .nil)

/-- An F-linear map in the equivalent form preserving x - a y. -/
def Lin (T : (I → K) → J → K) : Prop :=
  ∀ (x y : I → K) (a : K) j, T (fun i => x i - a * y i) j = T x j - a * T y j

theorem Lin.zero {T : (I → K) → J → K} (h : Lin T) (j : J) :
    T (fun _ => 0) j = 0 := by
  have hz := h (fun _ => 0) (fun _ => 0) 1 j
  have eq : (fun _ : I => (0 : K) - 1 * 0) = (fun _ => 0) := by funext; grind
  rw [eq] at hz
  grind

theorem Lin.addmul {T : (I → K) → J → K} (h : Lin T)
    (x y : I → K) (a : K) (j : J) :
    T (fun i => a * x i + y i) j = a * T x j + T y j := by
  have e : (fun i => a * x i + y i) = (fun i => y i - (-a) * x i) := by funext; grind
  rw [e,h]
  grind

def rows (T : (I → K) → P → K) (A : Mat I J K) : Mat P J K :=
  fun p j => T (fun i => A i j) p

def tr (A : Mat I J K) : Mat J I K := fun j i => A i j

theorem Factors.transpose {r} {A : Mat I J K} (h : Factors r A) :
    Factors r (tr A) := by
  induction h with
  | nil => exact .nil
  | @cons r A x y _ ih =>
    have e : tr (fun i j => x i * y j + A i j) =
        (fun j i => y j * x i + tr A j i) := by funext; unfold tr; grind
    rw [e]
    exact .cons y x ih

theorem Factors.map {r} {A : Mat I J K} (h : Factors r A)
    {T : (I → K) → P → K} (ht : Lin T) : Factors r (rows T A) := by
  induction h with
  | nil =>
    have e : rows T (fun (_ : I) (_ : J) => 0) = (fun _ _ => 0) :=
      funext fun p => funext fun _ => ht.zero p
    rw [e]
    exact .nil
  | @cons r A x y _ ih =>
    have e : rows T (fun i j => x i * y j + A i j) =
        (fun p j => T x p * y j + rows T A p j) := by
      funext p j
      unfold rows
      have ec : (fun i => x i * y j + A i j) = (fun i => y j * x i + A i j) := by
        funext; grind
      rw [ec,ht.addmul]
      grind
    rw [e]
    exact .cons (T x) y ih

def changeBoth (T : (I → K) → P → K) (U : (J → K) → Q → K)
    (A : Mat I J K) : Mat P Q K := tr (rows U (tr (rows T A)))

theorem Factors.both {r} {A : Mat I J K} (h : Factors r A)
    {T : (I → K) → P → K} {U : (J → K) → Q → K}
    (ht : Lin T) (hu : Lin U) : Factors r (changeBoth T U A) :=
  (((h.map ht).transpose).map hu).transpose

/-! ## Comparisons and path integration -/

structure Graph (V E : Type) where
  src : E → V
  dst : E → V

variable {V W : Type}

/-- Connectivity ignores the arbitrary edge orientations. -/
inductive Reach (G : Graph V E) (u : V) : V → Prop where
  | refl : Reach G u u
  | along (e : E) : Reach G u (G.src e) → Reach G u (G.dst e)
  | back (e : E) : Reach G u (G.dst e) → Reach G u (G.src e)

def Connected (G : Graph V E) : Prop := ∀ u v, Reach G u v

def star (I : Type) : Graph (Option I) I := ⟨fun _ => none, some⟩

theorem star_connected (I : Type) : Connected (star I) := by
  intro u v
  have hu : Reach (star I) u none := by
    cases u with
    | none => exact .refl
    | some i => exact .back i .refl
  cases v with
  | none => exact hu
  | some j => exact .along j hu

def diff (G : Graph V E) (f : V → K) : E → K := fun e => f (G.dst e) - f (G.src e)

def mixed (G : Graph V E) (H : Graph W F) (A : Mat V W K) : Mat E F K :=
  fun e d => diff H (fun j => diff G (fun i => A i j) e) d

def center (A : Mat (Option I) (Option J) K) : Mat I J K := mixed (star I) (star J) A

theorem mixed_formula (G : Graph V E) (H : Graph W F) (A : Mat V W K) (e d) :
    mixed G H A e d = A (G.dst e) (H.dst d) - A (G.src e) (H.dst d) -
      A (G.dst e) (H.src d) + A (G.src e) (H.src d) := by
  unfold mixed diff
  grind

theorem center_formula (A : Mat (Option I) (Option J) K) (i j) :
    center A i j = A (some i) (some j) - A (some i) none -
      A none (some j) + A none none := by
  simp only [center,mixed,diff,star]
  grind

theorem integrate {G : Graph V E} {u v} (h : Reach G u v) :
    ∃ L : (E → K) → K,
      (∀ (x y : E → K) (a : K), L (fun i => x i - a * y i) = L x - a * L y) ∧
      (∀ f : V → K, L (diff G f) = f v - f u) := by
  induction h with
  | refl => exact ⟨fun _ => 0,by intros; grind,by intros; grind⟩
  | along e _ ih =>
    obtain ⟨L,hl,hd⟩ := ih
    refine ⟨fun x => L x + x e,?_,?_⟩
    · intro x y a
      dsimp only
      rw [hl]
      grind
    · intro f
      dsimp only
      rw [hd]
      unfold diff
      grind
  | back e _ ih =>
    obtain ⟨L,hl,hd⟩ := ih
    refine ⟨fun x => L x - x e,?_,?_⟩
    · intro x y a
      dsimp only
      rw [hl]
      grind
    · intro f
      dsimp only
      rw [hd]
      unfold diff
      grind

/-- Covers disconnected graphs too, provided each target edge remains in a component. -/
def Covers (G : Graph V E) (G' : Graph V P) : Prop :=
  ∀ p, Reach G (G'.src p) (G'.dst p)

theorem integrateAll {G : Graph V E} {G' : Graph V P} (hg : Covers G G') :
    ∃ T : (E → K) → P → K, Lin T ∧
      ∀ (f : V → K) p, T (diff G f) p = diff G' f p := by
  let hl (p : P) := integrate (K := K) (hg p)
  exact ⟨fun x p => Classical.choose (hl p) x,
    fun x y a p => (Classical.choose_spec (hl p)).1 x y a,
    fun f p => (Classical.choose_spec (hl p)).2 f⟩

theorem compare_linear {G : Graph V E} {G' : Graph V P}
    {H : Graph W F} {H' : Graph W Q} (hg : Covers G G') (hh : Covers H H') :
    ∃ T : (E → K) → P → K, ∃ U : (F → K) → Q → K,
      Lin T ∧ Lin U ∧ ∀ A : Mat V W K,
        changeBoth T U (mixed G H A) = mixed G' H' A := by
  obtain ⟨T,ht,hT⟩ := integrateAll (K := K) hg
  obtain ⟨U,hu,hU⟩ := integrateAll (K := K) hh
  refine ⟨T,U,ht,hu,?_⟩
  intro A
  have step : rows T (mixed G H A) = mixed G' H A := by
    funext p d
    let f : V → K := fun i => A i (H.dst d) - A i (H.src d)
    have e : (fun i => mixed G H A i d) = diff G f := by
      funext i
      unfold mixed diff f
      grind
    unfold rows
    rw [e,hT]
    unfold mixed diff f
    grind
  unfold changeBoth
  rw [step]
  funext p q'
  exact hU (fun j => diff G' (fun i => A i j) p) q'

theorem transfer {G : Graph V E} {G' : Graph V P}
    {H : Graph W F} {H' : Graph W Q} (hg : Covers G G') (hh : Covers H H')
    {A : Mat V W K} {r} (h : Factors r (mixed G H A)) :
    Factors r (mixed G' H' A) := by
  obtain ⟨T,U,ht,hu,e⟩ := compare_linear (K := K) hg hh
  rw [← e]
  exact h.both ht hu

theorem obs_bound (G : Graph (Option (Fin m)) E) (H : Graph (Option J) F)
    (A : Mat (Option (Fin m)) (Option J) K) :
    FinRank (mixed G H A) ∧ rank (mixed G H A) ≤ rank (center A) := by
  have hc := (rank_spec (A := center A) ⟨m,finite_rows _⟩).1
  have hb : Factors (rank (center A)) (mixed G H A) :=
    transfer (G := star _) (H := star _)
      (fun _ => star_connected _ _ _) (fun _ => star_connected _ _ _) hc
  exact ⟨⟨_,hb⟩, (rank_spec ⟨_,hb⟩).2 _ hb⟩

/-- EM-005, equality of the observed and full interaction ranks. -/
theorem connected_rank {G : Graph (Option (Fin m)) E} {H : Graph (Option J) F}
    (hg : Connected G) (hh : Connected H) (A : Mat (Option (Fin m)) (Option J) K) :
    rank (mixed G H A) = rank (center A) := by
  obtain ⟨hf,hle⟩ := obs_bound G H A
  apply Nat.le_antisymm hle
  apply (rank_spec (A := center A) ⟨m,finite_rows _⟩).2
  exact transfer (G' := star _) (H' := star _)
    (fun _ => hg _ _) (fun _ => hh _ _) (rank_spec hf).1

/-- All connected systems on the same vertices have exactly the same fibers. -/
theorem connected_data {G : Graph (Option I) E} {H : Graph (Option J) F}
    (hg : Connected G) (hh : Connected H)
    (A B : Mat (Option I) (Option J) K) :
    mixed G H A = mixed G H B ↔ center A = center B := by
  obtain ⟨T,U,_,_,e⟩ := compare_linear (K := K)
    (G := G) (H := H) (G' := star I) (H' := star J)
    (fun _ => hg _ _) (fun _ => hh _ _)
  obtain ⟨T',U',_,_,e'⟩ := compare_linear (K := K)
    (G := star I) (H := star J) (G' := G) (H' := H)
    (fun _ => star_connected _ _ _) (fun _ => star_connected _ _ _)
  unfold center
  constructor
  · intro h
    rw [← e A, ← e B, h]
  · intro h
    rw [← e' A, ← e' B, h]

/-! ## No q linear measurements can separate zero from all vectors of dimension > q. -/

def Supported (s : List I) (x : I → K) := ∀ i, i ∉ s → x i = 0

/-- Eliminate one coordinate of the range, sacrificing at most one coordinate
of the domain. No dimension theorem or matrix facts are assumed. -/
theorem small_kernel [DecidableEq I] (s : List I) (hs : s.Nodup)
    (T : (I → K) → Fin q → K) (ht : Lin T) (hlt : q < s.length) :
    ∃ x, Supported s x ∧ (∃ i, x i ≠ 0) ∧ ∀ j, T x j = 0 := by
  induction q generalizing s with
  | zero =>
    obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos hlt
    refine ⟨fun k => if k = i then 1 else 0,?_,⟨i,?_⟩,fun j => Fin.elim0 j⟩
    · intro k hk
      have : k ≠ i := by intro e; subst k; contradiction
      simp [this]
    · simpa using (Ne.symm (Field.zero_ne_one (α := K)))
  | succ q ih =>
    by_cases hex : ∃ x, Supported s x ∧ T x 0 ≠ 0
    · obtain ⟨v,hv,hp⟩ := hex
      have hv' : ∃ b, v b ≠ 0 := by
        apply Classical.byContradiction
        intro hn
        have ev : v = (fun _ => 0) := by
          funext b
          exact Classical.byContradiction fun h => hn ⟨b,h⟩
        exact hp (ev ▸ ht.zero 0)
      obtain ⟨b,hb⟩ := hv'
      have hmem : b ∈ s := Classical.byContradiction fun hn => hb (hv b hn)
      let U := fun (x : I → K) (j : Fin q) =>
        T x j.succ - (T x 0 / T v 0) * T v j.succ
      have hu : Lin U := by
        intro x y a j
        unfold U
        rw [ht,ht]
        simp only [Field.div_eq_mul_inv]
        grind
      have hlen : q < (s.erase b).length := by
        rw [List.length_erase_of_mem hmem]
        omega
      obtain ⟨x,hx,⟨i,hi⟩,hk⟩ := ih (s.erase b) (hs.erase b) U hu hlen
      let a := T x 0 / T v 0
      refine ⟨fun k => x k - a * v k,?_,?_,?_⟩
      · intro k hn
        have hz := hx k (fun hm => hn (List.mem_of_mem_erase hm))
        dsimp only
        rw [hz,hv k hn]
        grind
      · by_cases ha : a = 0
        · exact ⟨i, by grind⟩
        · have hz := hx b hs.not_mem_erase
          exact ⟨b, by grind⟩
      · intro j
        rw [ht]
        cases j using Fin.cases with
        | zero => dsimp [a]; grind
        | succ k => exact hk k
    · let U := fun (x : I → K) (j : Fin q) => T x j.succ
      have hu : Lin U := fun x y a j => ht x y a j.succ
      obtain ⟨x,hx,hne,hk⟩ := ih s hs U hu (by omega)
      refine ⟨x,hx,hne,?_⟩
      intro j
      cases j using Fin.cases with
      | zero => exact Classical.byContradiction fun h => hex ⟨x,hx,h⟩
      | succ k => exact hk k

theorem dimension_obstruction {d : Nat} (T : (Fin d → K) → Fin q → K)
    (ht : Lin T) (hlt : q < d) :
    ∃ x, (∃ i, x i ≠ 0) ∧ T x = T (fun _ => 0) := by
  obtain ⟨x,_,hne,hk⟩ := small_kernel (List.finRange d) (List.nodup_finRange d)
    T ht (by simpa using hlt)
  exact ⟨x,hne,funext fun j => (hk j).trans (ht.zero j).symm⟩

/-! ## Parametrizing interaction data and counting scalar outputs -/

/-- Coordinates for an m by n array in a vector of length m*n. -/
def ix (i : Fin m) (j : Fin n) : Fin (m*n) :=
  ⟨n * i.val + j.val, by
    have h := Nat.mul_le_mul_left n i.isLt
    rw [Nat.mul_succ] at h
    rw [Nat.mul_comm m n]
    omega⟩

theorem ix_surj (z : Fin (m*n)) : ∃ i j, ix i j = z := by
  have hn : 0 < n := by
    have hz := z.isLt
    by_cases e : n = 0
    · have : m * n = 0 := by simp [e]
      omega
    · omega
  have hi := (Nat.div_lt_iff_lt_mul hn).mpr z.isLt
  exact ⟨⟨_,hi⟩,⟨_,Nat.mod_lt z.val hn⟩,Fin.eq_of_val_eq (Nat.div_add_mod z.val n)⟩

theorem ix_inj {i i' : Fin m} {j j' : Fin n} (e : ix i j = ix i' j') :
    i = i' ∧ j = j' := by
  have a := congrArg Fin.val e
  change n * i.val + j.val = n * i'.val + j'.val at a
  have h : i.val = i'.val := by
    have h' : ∀ (a b c d : Nat), a < b → c < n → n * a + c < n * b + d := by
      intro a b c d hab hc
      have hm := Nat.mul_le_mul_left n hab
      rw [Nat.mul_succ] at hm
      omega
    by_cases ha : i.val < i'.val
    · have := h' _ _ _ j'.val ha j.isLt
      omega
    by_cases hb : i'.val < i.val
    · have := h' _ _ _ j.val hb j'.isLt
      omega
    omega
  rw [h] at a
  exact ⟨Fin.eq_of_val_eq h,Fin.eq_of_val_eq (by omega)⟩

def pad (A : Mat I J K) : Mat (Option I) (Option J) K
  | some i, some j => A i j
  | _, _ => 0

theorem center_pad (A : Mat I J K) : center (pad A) = A := by
  funext i j
  rw [center_formula]
  simp only [pad]
  grind

def MeasureLin (M : Mat I J K → P → K) :=
  ∀ A B (a : K) p, M (fun i j => A i j - a * B i j) p = M A p - a * M B p

def Identifies (M : Mat (Option (Fin m)) (Option (Fin n)) K → P → K) :=
  ∀ A B, M A = M B → rank (center A) = rank (center B)

theorem mixed_linear (G : Graph V E) (H : Graph W F) (ef : P → E × F) :
    MeasureLin (K := K) (fun A p => mixed G H A (ef p).1 (ef p).2) := by
  intro A B a p
  simp only [mixed,diff]
  grind

theorem compressed_collision (M : Mat (Option (Fin m)) (Option (Fin n)) K → Fin q → K)
    (hl : MeasureLin M) (hlt : q < m*n) :
    ∃ A, M A = M (fun _ _ => 0) ∧ rank (center A) ≠ 0 := by
  let S := fun (x : Fin (m*n) → K) => pad (fun (i : Fin m) (j : Fin n) => x (ix i j))
  let T := fun x => M (S x)
  have ht : Lin T := by
    intro x y a p
    have e : S (fun i => x i - a * y i) = (fun i j => S x i j - a * S y i j) := by
      funext i j
      cases i <;> cases j <;> simp only [S,pad] <;> grind
    unfold T
    rw [e,hl]
  obtain ⟨x,⟨z,hz⟩,h0⟩ := dimension_obstruction T ht hlt
  have sz : S (fun _ => 0) = (fun _ _ => 0) := by
    funext i j
    cases i <;> cases j <;> rfl
  unfold T at h0
  rw [sz] at h0
  refine ⟨S x,h0,?_⟩
  unfold S
  rw [center_pad]
  intro er
  have ez := (rank_zero_iff ⟨_,finite_rows _⟩).mp er
  obtain ⟨i,j,e⟩ := ix_surj z
  apply hz
  rw [← e]
  exact congrFun (congrFun ez i) j

/-- Lower bound applies even if measurements see the full original array A. -/
theorem lower_bound (M : Mat (Option (Fin m)) (Option (Fin n)) K → Fin q → K)
    (hl : MeasureLin M) (hi : Identifies M) : m*n ≤ q := by
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨A,he,hn⟩ := compressed_collision M hl h
  apply hn
  rw [hi _ _ he]
  apply (rank_zero_iff ⟨_,finite_rows _⟩).mpr
  funext i j
  rw [center_formula]
  grind

noncomputable def pairAt (z : Fin (m*n)) : Fin m × Fin n :=
  let h := ix_surj z
  ⟨Classical.choose h,Classical.choose (Classical.choose_spec h)⟩

theorem pairAt_ix (i : Fin m) (j : Fin n) : pairAt (ix i j) = (i,j) := by
  have h : ix (pairAt (ix i j)).1 (pairAt (ix i j)).2 = ix i j :=
    Classical.choose_spec (Classical.choose_spec (ix_surj (ix i j)))
  exact Prod.ext (ix_inj h).1 (ix_inj h).2

theorem connected_design {G : Graph (Option (Fin m)) (Fin m)}
    {H : Graph (Option (Fin n)) (Fin n)} (hg : Connected G) (hh : Connected H) :
    ∃ M : Mat (Option (Fin m)) (Option (Fin n)) K → Fin (m*n) → K,
      MeasureLin M ∧ Identifies M ∧ ∀ A i j, M A (ix i j) = mixed G H A i j := by
  let M := fun (A : Mat (Option (Fin m)) (Option (Fin n)) K) (z : Fin (m*n)) =>
    mixed G H A (pairAt z).1 (pairAt z).2
  have ef : ∀ A i j, M A (ix i j) = mixed G H A i j := by
    intro A i j
    simp [M,pairAt_ix]
  refine ⟨M,mixed_linear G H pairAt,?_,ef⟩
  intro A B h
  rw [← connected_rank hg hh A,← connected_rank hg hh B]
  have eq : mixed G H A = mixed G H B := by
    funext i j
    rw [← ef,← ef,h]
  rw [eq]

/-- EM-005, exact optimum among arbitrary fixed, noiseless linear designs. -/
theorem minimum_design (K : Type) [Field K] (m n : Nat) :
    (∃ M : Mat (Option (Fin m)) (Option (Fin n)) K → Fin (m*n) → K,
      MeasureLin M ∧ Identifies M) ∧
    (∀ q (M : Mat (Option (Fin m)) (Option (Fin n)) K → Fin q → K),
      MeasureLin M → Identifies M → m*n ≤ q) := by
  obtain ⟨M,hl,hi,_⟩ := connected_design (K := K)
    (star_connected (Fin m)) (star_connected (Fin n))
  exact ⟨⟨M,hl,hi⟩,fun _ M => lower_bound M⟩

/-! ## Selecting the comparisons inside the supplied graphs -/

def subgraph (G : Graph V E) (f : P → E) : Graph V P :=
  ⟨fun i => G.src (f i),fun i => G.dst (f i)⟩

theorem Reach.map {G : Graph V E} {u v} (h : Reach G u v)
    {H : Graph V P} (f : E → P)
    (hs : ∀ e, H.src (f e) = G.src e) (hd : ∀ e, H.dst (f e) = G.dst e) :
    Reach H u v := by
  induction h with
  | refl => exact .refl
  | along e _ ih =>
    rw [← hd]
    exact .along (f e) (by rw [hs]; exact ih)
  | back e _ ih =>
    rw [← hs]
    exact .back (f e) (by rw [hd]; exact ih)

theorem Reach.trans {G : Graph V E} {u v w} (h : Reach G u v) (h' : Reach G v w) :
    Reach G u w := by
  induction h' with
  | refl => exact h
  | along e _ ih => exact .along e ih
  | back e _ ih => exact .back e ih

theorem Reach.rev {G : Graph V E} {u v} (h : Reach G u v) : Reach G v u := by
  induction h with
  | refl => exact .refl
  | along e _ ih => exact Reach.trans (.back e .refl) ih
  | back e _ ih => exact Reach.trans (.along e .refl) ih

theorem cut {G : Graph V E} (P : V → Prop) {u v}
    (h : Reach G u v) (hu : P u) (hv : ¬P v) :
    ∃ e, (P (G.src e) ∧ ¬P (G.dst e)) ∨ (P (G.dst e) ∧ ¬P (G.src e)) := by
  induction h with
  | refl => contradiction
  | along e _ ih =>
    by_cases he : P (G.src e)
    · exact ⟨e,Or.inl ⟨he,hv⟩⟩
    · exact ih he
  | back e _ ih =>
    by_cases he : P (G.dst e)
    · exact ⟨e,Or.inr ⟨he,hv⟩⟩
    · exact ih he

def attached (s : List I) : Option I → Prop
  | none => True
  | some i => i ∉ s

/-- Each step selects an existing comparison crossing the attached/unattached cut. -/
theorem grow [DecidableEq I] {G : Graph (Option I) E} (hg : Connected G)
    (s : List I) (hs : s.Nodup) {k : Nat} (f : Fin k → E)
    (h : ∀ u, attached s u → Reach (subgraph G f) none u) :
    ∃ t : Fin (k + s.length) → E, Connected (subgraph G t) := by
  induction s using WellFounded.induction (measure List.length).wf generalizing k with
  | h s ih =>
    by_cases hp : 0 < s.length
    · obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos hp
      obtain ⟨e,he⟩ := cut (attached s) (hg none (some z)) trivial (by
        change ¬z ∉ s
        exact fun hn => hn hz)
      let g : Fin (k+1) → E := Fin.cases e f
      have old : ∀ u, attached s u → Reach (subgraph G g) none u :=
        fun u hu => (h u hu).map Fin.succ
          (by intro a; simp [subgraph,g]) (by intro a; simp [subgraph,g])
      have fresh : ∃ b, b ∈ s ∧ Reach (subgraph G g) none (some b) := by
        have lift : ∀ u, ¬attached s u → Reach (subgraph G g) none u →
            ∃ b, b ∈ s ∧ Reach (subgraph G g) none (some b) := by
          intro u hn hr
          cases u with
          | none => exact (hn trivial).elim
          | some b => exact ⟨b,Classical.byContradiction hn,hr⟩
        rcases he with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · apply lift _ h2
          have ha : Reach (subgraph G g) none ((subgraph G g).src 0) := by
            simpa [subgraph,g] using old _ h1
          simpa [subgraph,g] using Reach.along 0 ha
        · apply lift _ h2
          have ha : Reach (subgraph G g) none ((subgraph G g).dst 0) := by
            simpa [subgraph,g] using old _ h1
          simpa [subgraph,g] using Reach.back 0 ha
      obtain ⟨b,hb,hr⟩ := fresh
      have hl := List.length_erase_of_mem hb
      have step : ∀ u, attached (s.erase b) u → Reach (subgraph G g) none u := by
        intro u hu
        cases u with
        | none => exact .refl
        | some a =>
          by_cases eab : a = b
          · exact eab.symm ▸ hr
          · exact old (some a) (fun ha => hu ((List.mem_erase_of_ne eab).mpr ha))
      have lt : (s.erase b).length < s.length := by omega
      have ein : k + s.length = k+1 + (s.erase b).length := by omega
      rw [ein]
      exact ih (s.erase b) lt (hs.erase b) g step
    · have ez : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst s
      have reach : ∀ u, Reach (subgraph G f) none u := by
        intro u
        apply h
        cases u <;> simp [attached]
      exact ⟨f,fun u v => (reach u).rev.trans (reach v)⟩

theorem spanning {G : Graph (Option (Fin m)) E} (hg : Connected G) :
    ∃ f : Fin m → E, Connected (subgraph G f) := by
  have h : ∀ u, attached (List.finRange m) u → Reach (subgraph G (Fin.elim0 (α := E))) none u := by
    intro u hu
    cases u with
    | none => exact .refl
    | some i => exact (hu (List.mem_finRange i)).elim
  have ha := grow hg (List.finRange m) (List.nodup_finRange m) Fin.elim0 h
  rw [List.length_finRange,Nat.zero_add] at ha
  exact ha

theorem spanning_design {G : Graph (Option (Fin m)) E}
    {H : Graph (Option (Fin n)) F} (hg : Connected G) (hh : Connected H) :
    ∃ f : Fin m → E, ∃ g : Fin n → F,
      Connected (subgraph G f) ∧ Connected (subgraph H g) ∧
      ∃ M : Mat (Option (Fin m)) (Option (Fin n)) K → Fin (m*n) → K,
      MeasureLin M ∧ Identifies M ∧ ∀ A i j, M A (ix i j) = mixed G H A (f i) (g j) := by
  obtain ⟨f,hf⟩ := spanning hg
  obtain ⟨g,hg'⟩ := spanning hh
  exact ⟨f,g,hf,hg',connected_design hf hg'⟩

#print axioms rank_spec
#print axioms rank_zero_iff
#print axioms compare_linear
#print axioms obs_bound
#print axioms connected_rank
#print axioms connected_data
#print axioms dimension_obstruction
#print axioms center_pad
#print axioms compressed_collision
#print axioms lower_bound
#print axioms connected_design
#print axioms minimum_design
#print axioms spanning
#print axioms spanning_design
end MDTP.Comparisons
