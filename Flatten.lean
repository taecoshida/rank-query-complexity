import RankUpper

namespace MDTP.Adaptive
open MDTP.Comparisons MDTP.Decision Lean.Grind
variable {m n : Nat} {K : Type}

def flatIndex (i : Fin m) (j : Fin n) : Fin (m*n) :=
  ⟨i.val*n+j.val,by
    have a := Nat.mul_le_mul_right n (show i.val+1 ≤ m by omega)
    rw [Nat.add_mul,Nat.one_mul] at a
    omega⟩

theorem npos (x : Fin (m*n)) : 0<n := by
  apply Classical.byContradiction
  intro h
  have e : n=0 := by omega
  have h := x.isLt
  simp [e] at h

def rowIndex (x : Fin (m*n)) : Fin m :=
  ⟨x.val/n,(Nat.div_lt_iff_lt_mul (npos x)).mpr x.isLt⟩

def colIndex (x : Fin (m*n)) : Fin n :=
  ⟨x.val%n,Nat.mod_lt _ (npos x)⟩

theorem row_flat (i : Fin m) (j : Fin n) : rowIndex (flatIndex i j) = i := by
  apply Fin.ext
  change (i.val*n+j.val)/n = i.val
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt j.isLt),Nat.div_eq_of_lt j.isLt,Nat.zero_add]

theorem col_flat (i : Fin m) (j : Fin n) : colIndex (flatIndex i j) = j := by
  apply Fin.ext
  change (i.val*n+j.val)%n = j.val
  rw [Nat.mul_comm i.val n,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]

theorem flat_row_col (x : Fin (m*n)) : flatIndex (rowIndex x) (colIndex x) = x := by
  apply Fin.ext
  change (x.val/n)*n+x.val%n = x.val
  rw [Nat.mul_comm,Nat.div_add_mod]

def unflatten (v : Fin (m*n) → K) : Rect m n K := fun i j => v (flatIndex i j)
def flatten (A : Rect m n K) : Fin (m*n) → K := fun x => A (rowIndex x) (colIndex x)

theorem flatten_unflatten (v : Fin (m*n) → K) : flatten (unflatten (m:=m) (n:=n) v) = v := by
  funext x
  simp only [flatten,unflatten,flat_row_col]

theorem unflatten_flatten (A : Rect m n K) : unflatten (flatten A) = A := by
  funext i j
  simp only [unflatten,flatten,row_flat,col_flat]

theorem unflatten_injective :
    ∀ x y : Fin (m*n) → K, unflatten (m:=m) (n:=n) x = unflatten y → x = y := by
  intro x y h
  have e := congrArg flatten h
  simpa only [flatten_unflatten] using e

theorem unflatten_surjective :
    ∀ A : Rect m n K, ∃ x : Fin (m*n) → K, unflatten x = A :=
  fun A => ⟨flatten A,unflatten_flatten A⟩

theorem unflatten_combine [Field K] (x y : Fin (m*n) → K) (a : K) :
    unflatten (m:=m) (n:=n) (fun i => x i + a*y i) =
      (fun i j => unflatten x i j + a*unflatten y i j) := rfl

theorem unflatten_zero [Field K] :
    unflatten (m:=m) (n:=n) (fun _ => (0:K)) = fun _ _ => 0 := rfl

theorem rowLinear_affine [Field K] {q : Rect m n K → K} (h : RowLinear q)
    (x y : Fin (m*n) → K) (a : K) :
    q (unflatten (fun i => x i + a*y i)) =
      q (unflatten x) + a*(q (unflatten y)-q (fun _ _=>0)) := by
  obtain ⟨i,L,hL,rfl⟩ := h
  change L (fun j => x (flatIndex i j)+a*y (flatIndex i j)) =
    L (fun j => x (flatIndex i j)) + a*(L (fun j => y (flatIndex i j))-L (fun _=>0))
  rw [hL.zero]
  have e : (fun j => x (flatIndex i j)+a*y (flatIndex i j)) =
    (fun j => a*y (flatIndex i j)+x (flatIndex i j)) := by funext j; grind
  rw [e,hL.addmul]
  grind

theorem valid_weaken {X F B : Type} {a b : (X → F) → Prop}
    (T : Tree X F B) (h : T.valid a) (himp : ∀ q, a q → b q) : T.valid b := by
  induction T with
  | leaf => trivial
  | query q next ih => exact ⟨himp q h.1,fun k => ih k (h.2 k)⟩

theorem unflatten_tree_valid [Field K] {β : Type} {T : Tree (Rect m n K) K β} (h : T.valid RowLinear) :
    T.valid (fun q => ∀ (x y : Fin (m*n) → K) (a : K),
      q (unflatten (fun i => x i+a*y i)) =
        q (unflatten x)+a*(q (unflatten y)-q (unflatten (fun _=>0)))) :=
  valid_weaken T h (fun _ hq => rowLinear_affine hq)

#print axioms unflatten_injective
#print axioms unflatten_surjective
#print axioms unflatten_tree_valid
end MDTP.Adaptive

