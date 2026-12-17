import AdaptiveRank
namespace MDTP.Adaptive

theorem norm_abs_not_dvd (q m n r : Nat) (hq : 1<q) (hm:r≤m) (hn:r≤n) :
    ¬q ∣ (AdaptiveRank.normal (q:Int) n m r).natAbs := by
  intro h
  have h' : (q:Int) ∣ AdaptiveRank.normal (q:Int) n m r :=
    Int.natAbs_dvd_natAbs.mp (by simpa using h)
  have hmod := Int.emod_eq_zero_of_dvd h'
  rw [AdaptiveRank.norm_mod _ _ _ _ hm hn] at hmod
  have hz : (q:Int) ∣ (-1:Int)^r := Int.dvd_of_emod_eq_zero hmod
  have ha : ((-1:Int)^r).natAbs = 1 := by simp [Int.natAbs_pow]
  have hh := Int.natAbs_dvd_natAbs.mpr hz
  rw [ha,Int.natAbs_natCast,Nat.dvd_one] at hh
  omega

theorem rank_count_factor (q m n r c : Nat) (hn:r≤n)
    (h : (c:Int)=AdaptiveRank.raw (q:Int) n m r) :
    c = q^(AdaptiveRank.tri r)*(AdaptiveRank.normal (q:Int) n m r).natAbs := by
  rw [AdaptiveRank.normal_factor _ _ _ _ hn] at h
  have e := congrArg Int.natAbs h
  simpa only [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_pow] using e

theorem tri_mono (a b : Nat) (h : a≤b) :
    AdaptiveRank.tri a ≤ AdaptiveRank.tri b := by
  induction b with
  | zero =>
    have e : a=0 := by omega
    simp [e]
  | succ b ih =>
    by_cases hb : a≤b
    · have e := ih hb
      rw [AdaptiveRank.tri]
      omega
    · have e : a=b+1 := by omega
      simp [e]

theorem tri_strict (t r : Nat) (ht:0<t) (hr:t<r) :
    AdaptiveRank.tri t + 1 ≤ AdaptiveRank.tri r := by
  have h := tri_mono (t+1) r (by omega)
  rw [AdaptiveRank.tri] at h
  omega

theorem count_disjoint {X : Type} (l : List X) (p q : X→Bool)
    (h : ∀ x, ¬(p x=true ∧ q x=true)) :
    l.countP (fun x=> p x || q x) = l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.countP_cons,ih]
    have hx := h x
    cases hp : p x <;> cases hq : q x <;> simp [hp,hq] at hx ⊢ <;> omega

theorem count_interval {X : Type} (l : List X) (ρ : X→Nat) (p : Nat→Bool)
    (a b : Nat) :
    l.countP (fun x=> p (ρ x) && decide (a≤ρ x ∧ ρ x<a+b)) =
       ((List.range' a b).map fun r=> if p r then l.countP (fun x=>decide (ρ x=r)) else 0).sum := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    let u : X→Bool := fun x => p (ρ x) && decide (ρ x=a)
    let v : X→Bool := fun x => p (ρ x) && decide (a+1≤ρ x ∧ ρ x<a+1+b)
    have e : (fun x => p (ρ x) && decide (a≤ρ x ∧ ρ x<a+(b+1))) = (fun x => u x || v x) := by
      funext x
      unfold u v
      by_cases hp : p (ρ x)=true
      · simp [hp]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
        omega
      · have h : p (ρ x)=false := by cases h':p (ρ x) <;> simp_all
        simp [h]
    rw [e,count_disjoint l u v (by intro x; simp [u,v]; omega)]
    rw [List.range'_succ,List.map_cons,List.sum_cons]
    have hu : l.countP u = if p a then l.countP (fun x=>decide (ρ x=a)) else 0 := by
      cases hp:p a with
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        apply List.countP_eq_zero.mpr
        intro x hx
        simp only [u,Bool.and_eq_true,decide_eq_true_eq]
        intro h
        rw [h.2,hp] at h
        simp at h
      | true =>
        simp only [ite_true]
        apply List.countP_congr
        intro x hx
        simp only [u,Bool.and_eq_true,decide_eq_true_eq]
        constructor
        · intro h; exact h.2
        · intro h
          exact ⟨h ▸ hp,h⟩
    rw [hu,ih (a+1)]

/-- Divisibility contradiction for any list of input values whose rank-bucket
counts agree with the independently verified finite-field recurrence. -/
theorem count_lower {X : Type} (l : List X) (ρ : X→Nat) (p : Nat→Bool)
    (q m n t Q : Nat) (hq:1<q) (ht:0<t) (htm:t≤m) (htn:t≤n)
    (hr : ∀ x ∈ l, ρ x≤min m n)
    (hf : ∀ r<t, p r=false) (hpt:p t=true)
    (hraw : ∀ r≤min m n, (l.countP (fun x=>decide (ρ x=r)) : Int) =
      AdaptiveRank.raw (q:Int) n m r)
    (hdiv : q^(m*n-Q) ∣ l.countP (fun x=>p (ρ x))) :
    m*n-AdaptiveRank.tri t ≤ Q := by
  let R := min m n
  let c := fun r => l.countP (fun x=>decide (ρ x=r))
  let xs := (List.range' (t+1) (R-t)).map fun r => if p r then c r else 0
  have hR : t≤R := Nat.le_min.mpr ⟨htm,htn⟩
  have hz : ∀ r≤R, c r = q^(AdaptiveRank.tri r)*(AdaptiveRank.normal (q:Int) n m r).natAbs := by
    intro r h
    exact rank_count_factor _ _ _ _ _ (Nat.le_trans h (Nat.min_le_right _ _)) (hraw r h)
  have hc := count_interval l ρ p t (R-t+1)
  have e : l.countP (fun x=>p (ρ x)) = l.countP (fun x=>p (ρ x) && decide (t≤ρ x ∧ ρ x<t+(R-t+1))) := by
    apply List.countP_congr
    intro x hx
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    have hb := hr x hx
    constructor
    · intro hp
      refine ⟨hp,?_⟩
      have h1 : t≤ρ x := by
        apply Classical.byContradiction
        intro h
        rw [hf (ρ x) (by omega)] at hp
        contradiction
      exact ⟨h1,by omega⟩
    · intro h; exact h.1
  rw [e,hc,List.range'_succ,List.map_cons,List.sum_cons,hpt] at hdiv
  simp only [ite_true] at hdiv
  change _ ∣ c t + xs.sum at hdiv
  rw [hz t hR] at hdiv
  have hxs : ∀ x∈xs, q^(AdaptiveRank.tri t+1) ∣ x := by
    intro x hx
    obtain ⟨r,hrg,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,hi,hei⟩ := List.mem_range'.mp hrg
    have ht' : t<r := by omega
    have hr' : r≤R := by omega
    split
    · rw [hz r hr']
      exact Nat.dvd_trans (Nat.pow_dvd_pow _ (tri_strict t r ht ht')) (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_zero _
  apply Classical.byContradiction
  intro hh
  have hd : q^(AdaptiveRank.tri t+1) ∣ c t + xs.sum := by
    rw [hz t hR]
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega : AdaptiveRank.tri t+1 ≤ m*n-Q)) hdiv
  rw [hz t hR] at hd
  exact AdaptiveRank.head_exact q _ _ (by omega) (norm_abs_not_dvd q m n t hq htm htn) xs hxs hd

#print axioms count_lower
end MDTP.Adaptive


