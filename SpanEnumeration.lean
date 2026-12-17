import FiniteGeometry

namespace MDTP.Lower
open Lean.Grind MDTP.Comparisons
set_option linter.unusedSectionVars false
variable {K I : Type} [Field K]

theorem span_zero (xs : List (I → K)) : Span xs (fun _ => 0) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have h : Span (x::xs) (fun i => 0*x i + 0) := .cons x 0 ih
    have e : (fun i => 0*x i + 0) = (fun _ => 0) := by funext; grind
    rw [e] at h
    exact h

theorem span_head (x : I → K) (xs : List (I → K)) : Span (x::xs) x := by
  have h : Span (x::xs) (fun i => 1*x i + 0) := .cons x 1 (span_zero xs)
  have e : (fun i => 1*x i + 0) = x := by funext; grind
  rw [e] at h
  exact h

theorem span_weaken (x : I → K) {xs : List (I → K)} {v : I → K} (h : Span xs v) :
    Span (x::xs) v := by
  have hh : Span (x::xs) (fun i => 0*x i+v i) := .cons x 0 h
  have e : (fun i => 0*x i+v i) = v := by funext; grind
  rw [e] at hh
  exact hh

theorem span_mem {xs : List (I → K)} {v : I → K} (h : v ∈ xs) : Span xs v := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hh
    · exact span_head _ _
    · exact span_weaken _ (ih hh)

theorem span_transfer {xs ys : List (I → K)} (hs : ∀ x ∈ xs, Span ys x)
    {v : I → K} (hv : Span xs v) : Span ys v := by
  induction hv with
  | nil => exact span_zero ys
  | @cons xs w x a hw ih =>
    have hh := (ih (fun z hz => hs z (by simp [hz]))).minus (hs x (by simp)) (-a)
    have e : (fun i => w i - (-a)*x i) = (fun i => a*x i+w i) := by funext; grind
    rw [e] at hh
    exact hh

def spanEnum (e : Enumeration K) : List (I → K) → List (I → K)
  | [] => [fun _ => 0]
  | x::xs => e.values.flatMap fun a => (spanEnum e xs).map (fun v i => a*x i+v i)

theorem spanEnum_mem (e : Enumeration K) (xs : List (I → K)) (v : I → K) :
    v ∈ spanEnum e xs ↔ Span xs v := by
  induction xs generalizing v with
  | nil =>
    constructor
    · intro h
      have h' : v = (fun _ => 0) := by simpa [spanEnum] using h
      rw [h']
      exact .nil
    · intro h
      cases h
      simp [spanEnum]
  | cons x xs ih =>
    constructor
    · intro h
      obtain ⟨a,ha,hh⟩ := List.mem_flatMap.mp h
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hh
      exact .cons x a ((ih w).mp hw)
    · intro h
      obtain ⟨a,w,hw,rfl⟩ := head_span h
      exact List.mem_flatMap.mpr ⟨a,e.all _,List.mem_map.mpr ⟨w,(ih w).mpr hw,rfl⟩⟩

theorem spanEnum_length (e : Enumeration K) (xs : List (I → K)) :
    (spanEnum e xs).length = e.values.length^xs.length := by
  induction xs with
  | nil => simp [spanEnum]
  | cons x xs ih =>
    rw [spanEnum,List.length_flatMap]
    simp only [List.length_map,ih]
    rw [sum_const_map]
    simp [Nat.pow_succ,Nat.mul_comm]

theorem spanEnum_nodup (e : Enumeration K) (xs : List (I → K)) (h : Independent xs) :
    (spanEnum e xs).Nodup := by
  induction xs with
  | nil => simp [spanEnum]
  | cons x xs ih =>
    rw [spanEnum]
    change List.Pairwise (· ≠ ·) _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a ha
      apply nodup_inj_map _ _ (ih h.2)
      intro u v he
      funext j
      have hh := congrFun he j
      grind
    · apply e.nodup.imp
      intro a b hab u hu v hv eq
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
      have hy' := (spanEnum_mem e xs y).mp hy
      have hz' := (spanEnum_mem e xs z).mp hz
      have he : a-b ≠ 0 := by grind
      have hs := hz'.minus hy' 1
      have hm := (span_zero xs).minus hs (-(1/(a-b)))
      have ev : (fun i => 0 - (-(1/(a-b))) * (z i - 1*y i)) = x := by
        funext j
        have hh := congrFun eq j
        grind
      rw [ev] at hm
      exact h.1 hm

theorem q_gt_one (e : Enumeration K) : 1 < e.values.length := by
  have h : ([0,1] : List K).Nodup := by simp; grind
  have hs : ([0,1] : List K) ⊆ e.values := fun x _ => e.all x
  have hl := h.length_le_of_subset hs
  simp at hl
  omega

theorem span_size_compare (e : Enumeration K) {xs ys : List (I → K)}
    (hx : Independent xs) (h : ∀ x ∈ xs, Span ys x) : xs.length ≤ ys.length := by
  have hs : spanEnum e xs ⊆ spanEnum e ys := by
    intro v hv
    exact (spanEnum_mem e ys v).mpr (span_transfer h ((spanEnum_mem e xs v).mp hv))
  have hl := (spanEnum_nodup e xs hx).length_le_of_subset hs
  rw [spanEnum_length,spanEnum_length] at hl
  apply Classical.byContradiction
  intro hbad
  exact Nat.not_lt_of_ge hl (Nat.pow_lt_pow_right (q_gt_one e) (by omega))

noncomputable def isSpan (xs : List (I → K)) (v : I → K) : Bool :=
  @decide (Span xs v) (Classical.propDecidable _)

@[simp] theorem isSpan_iff (xs : List (I → K)) (v : I → K) :
    isSpan xs v = true ↔ Span xs v := by simp [isSpan]

theorem spanEnum_count (e : Enumeration K) {n : Nat} (xs : List (Vec K n))
    (hx : Independent xs) :
    (vectors e n).countP (isSpan xs) = e.values.length^xs.length := by
  rw [List.countP_eq_length_filter,← spanEnum_length e xs]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((vectors_nodup e n).filter _) (spanEnum_nodup e xs hx)).mpr
  intro v
  rw [List.mem_filter,spanEnum_mem,isSpan_iff]
  exact ⟨fun h => h.2,fun h => ⟨vectors_all e n v,h⟩⟩

#print axioms spanEnum_nodup
#print axioms span_size_compare
#print axioms spanEnum_count
end MDTP.Lower
