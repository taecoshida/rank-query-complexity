import RankElimination
import Batch
import AdaptiveRank

namespace MDTP.Adaptive
open MDTP.Comparisons MDTP.Decision Lean.Grind
variable {K : Type} [Field K] {β : Type}
variable {M N : Nat}

def residual {m n : Nat} (row : Fin m → Fin M) (T : (Fin N → K) → Fin n → K)
    (A : Rect M N K) : Rect m n K := fun i => T (A (row i))

/-- Every allowed question is a homogeneous scalar linear functional of one original input row.
In particular it is also a homogeneous scalar linear functional on the whole matrix. -/
def RowLinear (q : Rect M N K → K) : Prop :=
  ∃ i : Fin M, ∃ L : (Fin N → K) → K, Dual L ∧ q = fun A => L (A i)

/-- A deterministic decision tree, selecting a residual pivot only from the already obtained
answers, never from unqueried input entries. Classical choice specifies a fixed pivot selection. -/
noncomputable def solve (f : Nat → β) (t : Nat) : (m n r : Nat) →
    (Fin m → Fin M) → ((Fin N → K) → Fin n → K) → Tree (Rect M N K) K β
  | 0, _, r, _, _ => .leaf (f r)
  | _m+1, 0, r, _, _ => .leaf (f r)
  | m+1, n+1, r, row, T => by
    classical
    exact if r+(m+1)<t then .leaf (f 0)
    else batch (fun j A => T (A (row 0)) j) (fun v =>
      if h : ∃ p, v p ≠ 0 then
        solve f t m n (r+1) (fun i => row i.succ) (fun x => shrink (Classical.choose h) v (T x))
      else
        solve f t m (n+1) r (fun i => row i.succ) T)
termination_by m _ _ _ _ => m

theorem solve_correct (f : Nat → β) (t : Nat) (hf : ∀ s < t, f s = f 0)
    (m n r : Nat) (row : Fin m → Fin M) (T : (Fin N → K) → Fin n → K) (A : Rect M N K) :
    (solve f t m n r row T).run A = f (r + rank (residual row T A)) := by
  classical
  induction m generalizing n r with
  | zero => simp [solve,Tree.run,zero_height]
  | succ m ih =>
    cases n with
    | zero => simp [solve,Tree.run,zero_width]
    | succ n =>
      rw [solve]
      split
      · rename_i h
        change f 0 = f (r + rank (residual row T A))
        have b := Nat.le_trans (rank_bound (residual row T A)) (Nat.min_le_left _ _)
        exact (hf _ (by omega)).symm
      · rw [batch_run]
        split
        · rename_i h
          have e : rank (residual row T A) =
              rank (residual (fun i : Fin m => row i.succ)
                (fun x => shrink (Classical.choose h) (T (A (row 0))) (T x)) A) + 1 :=
            rank_eliminate _ (Classical.choose h) (Classical.choose_spec h)
          rw [ih,e]
          congr 1
          change r+1 + rank (residual (fun i : Fin m => row i.succ)
              (fun x => shrink (Classical.choose h) (T (A (row 0))) (T x)) A) =
              r + (rank (residual (fun i : Fin m => row i.succ)
                (fun x => shrink (Classical.choose h) (T (A (row 0))) (T x)) A) + 1)
          omega
        · rename_i h
          have z : (residual row T A) 0 = fun _ => 0 := by
            funext j
            apply Classical.byContradiction
            intro hn
            exact h ⟨j,hn⟩
          have e : rank (residual row T A) =
              rank (residual (fun i : Fin m => row i.succ) T A) := zero_first_row _ z
          rw [ih,e]

theorem solve_valid (f : Nat → β) (t : Nat)
    (m n r : Nat) (row : Fin m → Fin M) (T : (Fin N → K) → Fin n → K) (hT : Lin T) :
    (solve f t m n r row T).valid RowLinear := by
  classical
  induction m generalizing n r with
  | zero => simp [solve,Tree.valid]
  | succ m ih =>
    cases n with
    | zero => simp [solve,Tree.valid]
    | succ n =>
      rw [solve]
      split
      · trivial
      · apply batch_valid
        · intro j
          exact ⟨row 0,fun x => T x j,fun x y a => hT x y a j,rfl⟩
        · intro v
          split
          · rename_i h
            apply ih
            intro x y a j
            have e : T (fun i => x i - a * y i) = (fun i => T x i - a * T y i) := funext (hT x y a)
            simp only [e]
            exact shrink_lin (Classical.choose h) v (T x) (T y) a j
          · exact ih _ _ _ _ hT

theorem solve_depth (f : Nat → β) (t : Nat) (m n r : Nat) (hN : n+r=N)
    (row : Fin m → Fin M) (T : (Fin N → K) → Fin n → K) :
    (solve f t m n r row T).depthLE (AdaptiveRank.quota N t m) := by
  classical
  induction m generalizing n r with
  | zero => simp [solve,Tree.depthLE]
  | succ m ih =>
    cases n with
    | zero => simp [solve,Tree.depthLE]
    | succ n =>
      rw [solve]
      split
      · trivial
      · rename_i h
        refine depthLE_mono (batch_depth _ _ (AdaptiveRank.quota N t m) ?_) ?_
        · intro v
          split
          · exact ih _ _ (by omega) _ _
          · exact ih _ _ hN _ _
        · rw [AdaptiveRank.quota]
          omega

/-- Full-domain upper bound for arbitrary rank classification. All paths of the deterministic
scalar-query tree have depth at most m*n - t*(t-1)/2, where tri t is the triangular number. -/
theorem adaptive_upper (m n : Nat) (f : Nat → β) (t : Nat) (htm : t ≤ m) (htn : t ≤ n)
    (hf : ∀ s < t, f s = f 0) :
    ∃ tree : Tree (Rect m n K) K β,
      (∀ A, tree.run A = f (rank A)) ∧
      tree.valid RowLinear ∧ tree.depthLE (m*n - AdaptiveRank.tri t) ∧
      (∀ A, tree.cost A ≤ m*n - AdaptiveRank.tri t) := by
  let tree : Tree (Rect m n K) K β := solve f t m n 0 id id
  have h := solve_depth (M:=m) (N:=n) (K:=K) f t m n 0 (by omega) id id
  rw [AdaptiveRank.upper n t m htn htm] at h
  refine ⟨tree,?_,?_,h,fun A => cost_le_depth h A⟩
  · intro A
    have c := solve_correct f t hf m n 0 id id A
    rw [Nat.zero_add] at c
    exact c
  · exact solve_valid f t m n 0 id id (by intro x y a j; rfl)

#print axioms solve_correct
#print axioms solve_valid
#print axioms solve_depth
#print axioms adaptive_upper

end MDTP.Adaptive


