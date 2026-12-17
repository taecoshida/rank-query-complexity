import ColumnRank
import AdaptiveRank
import Decision

namespace MDTP.Lower
open Lean.Grind MDTP.Comparisons
set_option linter.unusedSectionVars false

structure Enumeration (K : Type) where
  values : List K
  nodup : values.Nodup
  all : ∀ x : K, x ∈ values

abbrev Vec (K : Type) (n : Nat) := Fin n → K
def vecCons {K : Type} {n : Nat} (a : K) (v : Vec K n) : Vec K (n+1) :=
  Fin.cases a v

@[simp] theorem vecCons_zero {K : Type} {n : Nat} (a : K) (v : Vec K n) :
    vecCons a v 0 = a := Fin.cases_zero
@[simp] theorem vecCons_succ {K : Type} {n : Nat} (a : K) (v : Vec K n) (i : Fin n) :
    vecCons a v i.succ = v i := Fin.cases_succ i

theorem vecCons_eta {K : Type} {n : Nat} (v : Vec K (n+1)) :
    vecCons (v 0) (fun i => v i.succ) = v := by
  funext i
  cases i using Fin.cases <;> simp

theorem sum_const_map {A : Type} (l : List A) (k : Nat) :
    (l.map (fun _ => k)).sum = l.length*k := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem nodup_inj_map {A B : Type} (l : List A) (f : A → B) (hl : l.Nodup)
    (hf : ∀ a b, f a = f b → a = b) : (l.map f).Nodup :=
  List.pairwise_map.mpr (hl.imp (fun h e => h (hf _ _ e)))

def vectors {K : Type} (e : Enumeration K) : (n : Nat) → List (Vec K n)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => e.values.flatMap fun a => (vectors e n).map (vecCons a)

theorem vectors_all {K : Type} (e : Enumeration K) (n : Nat) :
    ∀ v : Vec K n, v ∈ vectors e n := by
  induction n with
  | zero =>
    intro v
    have h : v = fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
    simp [vectors,h]
  | succ n ih =>
    intro v
    unfold vectors
    exact List.mem_flatMap.mpr ⟨v 0,e.all _,List.mem_map.mpr ⟨_,ih _,vecCons_eta v⟩⟩

theorem vectors_length {K : Type} (e : Enumeration K) (n : Nat) :
    (vectors e n).length = e.values.length^n := by
  induction n with
  | zero => simp [vectors]
  | succ n ih =>
    rw [vectors,List.length_flatMap]
    simp only [List.length_map,ih]
    rw [sum_const_map,Nat.pow_succ,Nat.mul_comm]

theorem vectors_nodup {K : Type} (e : Enumeration K) (n : Nat) :
    (vectors e n).Nodup := by
  induction n with
  | zero => simp [vectors]
  | succ n ih =>
    rw [vectors]
    change List.Pairwise (· ≠ ·) (e.values.flatMap _) 
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a ha
      exact nodup_inj_map _ _ ih (fun x y he => by
        funext i
        exact congrFun he i.succ)
    · apply e.nodup.imp
      intro a b hab x hx y hy eq
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      exact hab (congrFun eq 0)

theorem enum_count_eq {A : Type} (l₁ l₂ : List A) (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) (p : A → Bool) :
    l₁.countP p = l₂.countP p :=
  List.Perm.countP_eq p ((List.perm_ext_iff_of_nodup h₁ h₂).mpr h)

#print axioms vectors_all
#print axioms vectors_nodup
#print axioms vectors_length
end MDTP.Lower
