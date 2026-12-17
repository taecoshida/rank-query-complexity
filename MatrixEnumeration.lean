import SpanEnumeration

namespace MDTP.Lower
open Lean.Grind MDTP.Comparisons
open Classical
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] {m n : Nat}

def pushCol (A : Rect m n K) (v : Vec K m) : Rect m (n+1) K :=
  fun i => vecCons (v i) (A i)
@[simp] theorem pushCol_head (A : Rect m n K) (v : Vec K m) : col (pushCol A v) 0 = v := by
  funext i; simp [col,pushCol]
@[simp] theorem pushCol_tail (A : Rect m n K) (v : Vec K m) (j : Fin n) :
    col (pushCol A v) j.succ = col A j := by funext i; simp [col,pushCol]

theorem rank_push (e : Enumeration K) (A : Rect m n K) (v : Vec K m)
    (js : List (Fin n)) (hl : js.length = rank A)
    (hg : Generates A (js.map (col A))) (hi : Independent (js.map (col A))) :
    rank (pushCol A v) = if Span (js.map (col A)) v then rank A else rank A+1 := by
  classical
  let xs := js.map (col A)
  let C := pushCol A v
  have hx : xs.length = rank A := by simp [xs,hl]
  have hgen : Generates C (v::xs) := by
    intro j
    cases j using Fin.cases with
    | zero => simpa [C] using span_head v xs
    | succ j => simpa [C] using span_weaken v (hg j)
  obtain ⟨ks,hk,hC,hiC⟩ := column_basis C
  let ys := ks.map (col C)
  have hy : ys.length = rank C := by simp [ys,hk]
  have hgenA : Generates A ys := by
    intro j
    simpa [C] using hC j.succ
  have hlow := (column_rank A).2 ys hgenA
  rw [hy] at hlow
  have hhi := (column_rank C).2 (v::xs) hgen
  simp only [List.length_cons,hx] at hhi
  change rank C = _
  by_cases hv : Span xs v
  · have hgC : Generates C xs := by
      intro j
      cases j using Fin.cases with
      | zero => simpa [C] using hv
      | succ j => simpa [C] using hg j
    have hhi' := (column_rank C).2 xs hgC
    rw [hx] at hhi'
    simp only [← show xs = js.map (col A) from rfl,ite_eq_left hv]
    omega
  · have hs : ∀ x ∈ v::xs, Span ys x := by
      intro x hh
      rcases List.mem_cons.mp hh with rfl | hh
      · simpa [C] using hC 0
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hh
        exact hgenA j
    have hh := span_size_compare e (show Independent (v::xs) from ⟨hv,hi⟩) hs
    simp only [List.length_cons,hx,hy] at hh
    simp only [← show xs = js.map (col A) from rfl,ite_eq_right hv]
    omega

def matrices (e : Enumeration K) (m : Nat) : (n : Nat) → List (Rect m n K)
  | 0 => [fun _ j => Fin.elim0 j]
  | n+1 => (matrices e m n).flatMap fun A => (vectors e m).map (pushCol A)

theorem matrices_all (e : Enumeration K) (m n : Nat) :
    ∀ A : Rect m n K, A ∈ matrices e m n := by
  induction n with
  | zero =>
    intro A
    have h : A = fun _ j => Fin.elim0 j := by funext i j; exact Fin.elim0 j
    simp [matrices,h]
  | succ n ih =>
    intro A
    apply List.mem_flatMap.mpr
    refine ⟨fun i j => A i j.succ,ih _,List.mem_map.mpr ⟨col A 0,vectors_all e m _,?_⟩⟩
    funext i
    exact vecCons_eta (A i)

theorem matrices_nodup (e : Enumeration K) (m n : Nat) : (matrices e m n).Nodup := by
  induction n with
  | zero => simp [matrices]
  | succ n ih =>
    rw [matrices]
    change List.Pairwise (· ≠ ·) _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro A hA
      exact nodup_inj_map _ _ (vectors_nodup e m) (fun _ _ h => by
        have h' := congrArg (fun x => col x 0) h
        simpa using h')
    · apply ih.imp
      intro A B hab X hX Y hY eq
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hX
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hY
      apply hab
      funext i j
      exact congrFun (congrFun eq i) j.succ

noncomputable def isRank (r : Nat) (A : Rect m n K) : Bool :=
  decide (rank A = r)
@[simp] theorem isRank_iff (r : Nat) (A : Rect m n K) :
    isRank r A = true ↔ rank A = r := by simp [isRank]
noncomputable def rank_count (e : Enumeration K) (m n r : Nat) : Nat :=
  (matrices e m n).countP (isRank r)

theorem count_not {I : Type} (l : List I) (p : I → Bool) :
    l.countP (fun x => !p x) = l.length - l.countP p := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have h := List.countP_le_length (p:=p) (l:=as)
    cases hpa : p a <;> simp [hpa,ih] <;> omega

theorem rank_count_extension (e : Enumeration K) (A : Rect m n K) (r : Nat) :
    (vectors e m).countP (fun v => isRank (r+1) (pushCol A v)) =
      if rank A = r+1 then e.values.length^(r+1)
      else if rank A = r then e.values.length^m - e.values.length^r
      else 0 := by
  classical
  obtain ⟨js,hl,hg,hi⟩ := column_basis A
  let xs := js.map (col A)
  have hx : xs.length = rank A := by simp [xs,hl]
  have hcount := spanEnum_count e xs hi
  rw [hx] at hcount
  have hrank := fun v => rank_push e A v js hl hg hi
  by_cases h1 : rank A = r+1
  · rw [ite_eq_left h1]
    rw [← h1,← hcount]
    apply List.countP_congr
    intro v hv
    rw [isRank_iff,isSpan_iff,hrank v]
    by_cases hs : Span (js.map (col A)) v <;> simp [hs,h1,xs]
  · by_cases h2 : rank A = r
    · rw [ite_eq_right h1,ite_eq_left h2,← h2,← hcount,← vectors_length e m,← count_not]
      apply List.countP_congr
      intro v hv
      rw [isRank_iff,hrank v]
      by_cases hs : Span xs v
      · have hs' : Span (js.map (col A)) v := hs
        have he := (isSpan_iff xs v).mpr hs
        simp [he,hs']
      · have hs' : ¬Span (js.map (col A)) v := hs
        have he : isSpan xs v = false := by
          cases h : isSpan xs v <;> simp
          exact (hs ((isSpan_iff xs v).mp h)).elim
        simp [he,hs',h2]
    · rw [ite_eq_right h1,ite_eq_right h2]
      apply List.countP_eq_zero.mpr
      intro v hv
      rw [isRank_iff,hrank v]
      by_cases hs : Span xs v
      · have hs' : Span (js.map (col A)) v := hs
        simp [hs',h1]
      · have hs' : ¬Span (js.map (col A)) v := hs
        simp [hs',h2]

theorem sum_two_cases {I : Type} (l : List I) (f : I → Nat) (s : Nat) (a b : Nat) :
    (l.map fun x => if f x = s+1 then a else if f x = s then b else 0).sum =
      a * l.countP (fun x => decide (f x = s+1)) +
      b * l.countP (fun x => decide (f x = s)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons]
    by_cases h1 : f x = s+1
    · have h2 : f x ≠ s := by omega
      simp [h1,ih,Nat.mul_add]
      omega
    · by_cases h2 : f x = s
      · simp [h2,ih,Nat.mul_add]
        omega
      · simp [h1,h2,ih]

theorem rank_count_succ (e : Enumeration K) (m n r : Nat) :
    rank_count e m (n+1) (r+1) =
      e.values.length^(r+1)*rank_count e m n (r+1)+
      (e.values.length^m-e.values.length^r)*rank_count e m n r := by
  unfold rank_count
  rw [matrices,List.countP_flatMap]
  simp only [List.countP_map,Function.comp_def]
  have h := funext (fun A : Rect m n K => rank_count_extension e A r)
  rw [h]
  exact sum_two_cases _ rank r _ _

theorem rank_count_zero (e : Enumeration K) (m n : Nat) :
    rank_count e m n 0 = 1 := by
  unfold rank_count
  rw [List.countP_eq_length_filter]
  have he : ((matrices e m n).filter (isRank 0)).Perm [fun _ _ => 0] := by
    apply (List.perm_ext_iff_of_nodup ((matrices_nodup e m n).filter _) (by simp)).mpr
    intro A
    simp only [List.mem_filter,List.mem_singleton,isRank_iff]
    exact ⟨fun h => (zero_rank A).mp h.2,fun h => ⟨matrices_all e m n A,(zero_rank A).mpr h⟩⟩
  exact he.length_eq

theorem rank_count_empty (e : Enumeration K) (m r : Nat) :
    rank_count e m 0 (r+1)=0 := by
  apply List.countP_eq_zero.mpr
  intro A h
  rw [isRank_iff]
  have hb := rank_bound A
  simp at hb
  omega

theorem rank_count_raw (e : Enumeration K) (m n r : Nat) (hr : r ≤ m) :
    (rank_count e m n r : Int) = AdaptiveRank.raw (e.values.length : Int) m n r := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp [rank_count_zero,AdaptiveRank.raw]
    | succ r => simp [rank_count_empty,AdaptiveRank.raw]
  | succ n ih =>
    cases r with
    | zero => simp [rank_count_zero,AdaptiveRank.raw]
    | succ r =>
      rw [rank_count_succ]
      simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
      rw [Int.ofNat_sub (Nat.pow_le_pow_right (by have h := q_gt_one e; omega) (by omega)),
          Int.natCast_pow,Int.natCast_pow,ih (r+1) hr,ih r (by omega)]
      rfl

#print axioms rank_push
#print axioms matrices_all
#print axioms matrices_nodup
#print axioms rank_count_raw

end MDTP.Lower
