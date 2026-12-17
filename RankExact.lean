import Flatten
import RankCountArithmetic
import MatrixEnumeration
import TreeDivisibility

namespace MDTP.Adaptive
open MDTP.Comparisons MDTP.Decision MDTP.Lower Lean.Grind
variable {K β : Type} [Field K]

/-- Exact rank counts on the flattened input domain. -/
theorem flat_rank_count (e : Enumeration K) (m n r : Nat) (hr:r≤m) :
    ((vectors e (m*n)).countP (fun x=>isRank r (unflatten x:Rect m n K)):Int) =
      AdaptiveRank.raw (e.values.length:Int) m n r := by
  have h := enum_count_eq ((vectors e (m*n)).map (unflatten (m:=m) (n:=n)))
    (matrices e m n)
    (nodup_inj_map _ _ (vectors_nodup e _) unflatten_injective)
    (matrices_nodup e m n)
    (by intro A
        constructor
        · intro _; exact matrices_all e m n A
        · intro _
          obtain ⟨x,hx⟩ := unflatten_surjective A
          exact List.mem_map.mpr ⟨x,vectors_all e _ x,hx⟩)
    (isRank r)
  rw [List.countP_map] at h
  rw [show (fun x=>isRank r (unflatten x:Rect m n K)) = (isRank r ∘ unflatten) from rfl,h]
  exact rank_count_raw e m n r hr

/-- Allow every affine scalar question on the matrix entries, not just
the row-linear questions of our constructive upper bound. -/
def AffineQuestion (m n : Nat) (q : Rect m n K → K) : Prop :=
  Affine (fun x=>q (unflatten (m:=m) (n:=n) x))

theorem adaptive_lower (e : Enumeration K) (m n t Q : Nat) (f : Nat→β)
    (ht:0<t) (htm:t≤m) (htn:t≤n) (hf:∀ s<t, f s=f 0) (hd:f t≠f 0)
    (tree : Tree (Rect m n K) K β)
    (hv:tree.valid (AffineQuestion m n)) (hcorrect:∀ A, tree.run A=f (rank A))
    (hcost:∀ A, tree.cost A≤Q) :
    m*n-AdaptiveRank.tri t≤Q := by
  classical
  let accept := fun b : β => decide (b≠f 0)
  let p := fun r : Nat => accept (f r)
  let l := vectors e (m*n)
  let ρ := fun x : Vec K (m*n) => rank (unflatten x:Rect m n K)
  have hdiv := affine_tree_divisibility e Q (m*n) (unflatten (m:=m) (n:=n))
    tree hv (fun x=>hcost _) accept
  have hh : (fun x=>accept (tree.run (unflatten x:Rect m n K))) = fun x=>p (ρ x) := by
    funext x
    rw [hcorrect]
  rw [hh] at hdiv
  have h := count_lower l ρ p e.values.length n m t Q (q_gt_one e) ht htn htm
    (fun x _=> by simpa only [ρ,Nat.min_comm] using rank_bound (unflatten x:Rect m n K))
    (by intro r hr; simp [p,accept,hf r hr]) (by simp [p,accept,hd]) ?_ ?_
  · rwa [Nat.mul_comm] at h
  · intro r hr
    have hrm : r≤m := Nat.le_trans hr (Nat.min_le_right _ _)
    have he : l.countP (fun x=>decide (ρ x=r)) = l.countP (fun x=>isRank r (unflatten x:Rect m n K)) := by
      apply List.countP_congr
      intro x _
      simp [ρ]
    rw [he]
    exact flat_rank_count e m n r hrm
  · rwa [Nat.mul_comm]

/-- For a nonconstant rank classifier whose first departure from its rank-zero value
is at rank t, the exact optimal deterministic scalar-affine query budget on all matrices
over a finite field is m*n−tri(t). Existence and universal lower bound in the same tree model. -/
theorem adaptive_exact (e : Enumeration K) (m n t : Nat) (f : Nat→β)
    (ht:0<t) (htm:t≤m) (htn:t≤n) (hf:∀ s<t, f s=f 0) (hd:f t≠f 0) :
    (∃ tree : Tree (Rect m n K) K β,
      tree.valid (AffineQuestion m n) ∧
      (∀ A, tree.run A=f (rank A)) ∧ tree.depthLE (m*n-AdaptiveRank.tri t) ∧
      (∀ A, tree.cost A≤m*n-AdaptiveRank.tri t)) ∧
    (∀ (tree : Tree (Rect m n K) K β) (Q : Nat),
      tree.valid (AffineQuestion m n) →
      (∀ A, tree.run A=f (rank A)) →
      (∀ A, tree.cost A≤Q) →
      m*n-AdaptiveRank.tri t≤Q) := by
  obtain ⟨T,hc,hv,hd',hcost⟩ := adaptive_upper (K:=K) m n f t htm htn hf
  exact ⟨⟨T,unflatten_tree_valid hv,hc,hd',hcost⟩,
    fun tree Q => adaptive_lower e m n t Q f ht htm htn hf hd tree⟩

/-- If the rank classifier is constant on the attainable ranks, no queries are required. -/
theorem constant_classifier_zero (m n : Nat) (f : Nat→β)
    (hf : ∀ r≤min m n, f r=f 0) :
    ∃ tree : Tree (Rect m n K) K β,
      tree.valid RowLinear ∧ tree.valid (AffineQuestion m n) ∧ tree.depthLE 0 ∧
      (∀ A, tree.run A=f (rank A)) ∧ (∀ A, tree.cost A=0) := by
  refine ⟨.leaf (f 0),trivial,trivial,trivial,?_,fun _=>rfl⟩
  intro A
  exact (hf _ (rank_bound A)).symm

#print axioms constant_classifier_zero
#print axioms flat_rank_count
#print axioms adaptive_lower
#print axioms adaptive_exact

end MDTP.Adaptive

