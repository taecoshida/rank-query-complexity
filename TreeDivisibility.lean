import AffineFiber

namespace MDTP.Lower
open Lean.Grind MDTP.Decision
set_option linter.unusedSectionVars false
variable {K X B : Type} [Field K]

def splitEnum (e : Enumeration K) {n : Nat} (f : Vec K (n+1) → K)
    (i : Fin (n+1)) : List (Vec K (n+1)) :=
  e.values.flatMap fun b => (vectors e n).map (param f i b)

theorem splitEnum_all (e : Enumeration K) {n : Nat} (f : Vec K (n+1) → K)
    (hf : Affine f) (i : Fin (n+1)) (hc : coeff f i ≠ 0)
    (x : Vec K (n+1)) : x ∈ splitEnum e f i := by
  exact List.mem_flatMap.mpr ⟨f x,e.all _,List.mem_map.mpr
    ⟨_,vectors_all e n _,param_surj hf i hc x⟩⟩

theorem splitEnum_nodup (e : Enumeration K) {n : Nat} (f : Vec K (n+1) → K)
    (hf : Affine f) (i : Fin (n+1)) (hc : coeff f i ≠ 0) :
    (splitEnum e f i).Nodup := by
  unfold splitEnum
  change List.Pairwise (· ≠ ·) _
  apply List.pairwise_flatMap.mpr
  constructor
  · intro b hb
    exact nodup_inj_map _ _ (vectors_nodup e n) (fun _ _ h => param_inj i h)
  · apply e.nodup.imp
    intro a b hab x hx y hy eq
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    have h := congrArg f eq
    rw [param_answer hf i hc,param_answer hf i hc] at h
    exact hab h

theorem splitEnum_count (e : Enumeration K) {n : Nat} (f : Vec K (n+1) → K)
    (hf : Affine f) (i : Fin (n+1)) (hc : coeff f i ≠ 0)
    (p : Vec K (n+1) → Bool) :
    (vectors e (n+1)).countP p =
      (e.values.map fun b => (vectors e n).countP (fun v => p (param f i b v))).sum := by
  rw [enum_count_eq _ (splitEnum e f i) (vectors_nodup e _) (splitEnum_nodup e f hf i hc)
    (fun x => ⟨fun _ => splitEnum_all e f hf i hc x,fun _ => vectors_all e _ x⟩)]
  simp only [splitEnum,List.countP_flatMap,List.countP_map,Function.comp_def]

theorem valid_param {n : Nat} (T : Vec K (n+1) → X) (t : Tree X K B)
    (ht : t.valid (fun q => Affine (fun x => q (T x))))
    (f : Vec K (n+1) → K) (hf : Affine f) (i : Fin (n+1)) (hc : coeff f i ≠ 0) (b : K) :
    t.valid (fun q => Affine (fun x => q (T (param f i b x)))) := by
  induction t with
  | leaf => trivial
  | query q next ih =>
    change Affine (fun x => q (T x)) ∧ _ at ht
    change Affine (fun x => q (T (param f i b x))) ∧ _
    exact ⟨param_affine hf i hc b _ ht.1,fun k => ih k (ht.2 k)⟩

theorem count_constant {A : Type} (l : List A) (b : Bool) :
    l.countP (fun _ => b) = if b then l.length else 0 := by
  induction l with
  | nil => simp
  | cons a as ih => cases b <;> simp [ih]

-- Every accepting set of a scalar affine query tree of actual worst-path
-- cost at most Q has cardinality divisible by q^(n-Q).
theorem affine_tree_divisibility (e : Enumeration K) (Q n : Nat) (T : Vec K n → X)
    (t : Tree X K B) (ht : t.valid (fun q => Affine (fun x => q (T x))))
    (hcost : ∀ x, t.cost (T x) ≤ Q) (p : B → Bool) :
    e.values.length^(n-Q) ∣ (vectors e n).countP (fun x => p (t.run (T x))) := by
  induction Q generalizing n T t with
  | zero =>
    cases t with
    | leaf b =>
      change _ ∣ (vectors e n).countP (fun _ => p b)
      rw [count_constant,vectors_length]
      split <;> simp
    | query q next =>
      have h := hcost (zeroVec K n)
      simp [Tree.cost] at h
  | succ Q ih =>
    cases n with
    | zero => simp
    | succ n =>
      cases t with
      | leaf b =>
        change _ ∣ (vectors e (n+1)).countP (fun _ => p b)
        rw [count_constant,vectors_length]
        split
        · exact Nat.pow_dvd_pow _ (by omega)
        · simp
      | query q next =>
        let f : Vec K (n+1) → K := fun x => q (T x)
        have hf : Affine f := ht.1
        by_cases hconst : ∀ i, f (unitVec i) = f (zeroVec K (n+1))
        · have hfconst := affine_constant f hf hconst
          let b : K := f (zeroVec K (n+1))
          have hr : ∀ x, f x = b := hfconst
          have hchild : ∀ x, (next b).cost (T x) ≤ Q := by
            intro x
            have h := hcost x
            change (next (f x)).cost (T x)+1 ≤ Q+1 at h
            rw [hr x] at h
            omega
          have hdiv := ih (n+1) T (next b) (ht.2 b) hchild
          apply Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega : n+1-(Q+1) ≤ n+1-Q))
          have hp : (fun x => p ((Tree.query q next).run (T x))) =
              (fun x => p ((next b).run (T x))) := by
            funext x
            change p ((next (f x)).run (T x)) = p ((next b).run (T x))
            rw [hr]
          rw [hp]
          exact hdiv
        · obtain ⟨i,hi⟩ := Classical.not_forall.mp hconst
          have hc : coeff f i ≠ 0 := by unfold coeff; grind
          rw [splitEnum_count e f hf i hc]
          have hsum :
              e.values.length^(n-Q) ∣
                (e.values.map fun b => (vectors e n).countP
                    (fun x => p ((Tree.query q next).run (T (param f i b x))))).sum := by
            apply AdaptiveRank.sum_dvd
            intro k hk
            obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hk
            have hchild : ∀ x, (next b).cost (T (param f i b x)) ≤ Q := by
              intro x
              have h := hcost (param f i b x)
              change (next (f (param f i b x))).cost (T (param f i b x))+1 ≤ Q+1 at h
              rw [param_answer hf i hc] at h
              omega
            have hvalid := valid_param T (next b) (ht.2 b) f hf i hc b
            have hdiv := ih n (fun x => T (param f i b x)) (next b) hvalid hchild
            have hp : (fun x => p ((Tree.query q next).run (T (param f i b x)))) =
                (fun x => p ((next b).run (T (param f i b x)))) := by
              funext x
              change p ((next (f (param f i b x))).run (T (param f i b x))) =
                p ((next b).run (T (param f i b x)))
              rw [param_answer hf i hc]
            rw [hp]
            exact hdiv
          simpa using hsum

#print axioms splitEnum_all
#print axioms splitEnum_nodup
#print axioms affine_tree_divisibility
end MDTP.Lower
