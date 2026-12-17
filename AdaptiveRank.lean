import Std
/-! Arithmetic of the exact adaptive rank-classification bound.
    The concrete finite-field rank-stratum cardinalities and the affine-fiber
    cardinalities are separate mathematical input (see report).
    This file proves what follows from those cardinality facts.
-/
namespace AdaptiveRank
theorem sum_dvd (d : Nat) (xs : List Nat) (h : ∀ x ∈ xs, d ∣ x) : d ∣ xs.sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    exact Nat.dvd_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem head_exact (q e u : Nat) (hq : 0 < q) (hu : ¬q ∣ u)
    (xs : List Nat) (hxs : ∀ x ∈ xs, q^(e+1) ∣ x) :
    ¬ q^(e+1) ∣ (q^e*u :: xs).sum := by
  intro hc
  have ht := sum_dvd _ _ hxs
  simp only [List.sum_cons] at hc
  have hd := Nat.dvd_sub hc ht
  rw [Nat.add_sub_cancel] at hd
  rw [Nat.pow_succ] at hd
  exact hu (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hq) hd)

theorem lower (q N Q e u : Nat) (hq : 0 < q) (hu : ¬q ∣ u)
    (xs : List Nat) (hxs : ∀ x ∈ xs, q^(e+1) ∣ x)
    (leaves : List Nat) (hl : ∀ x ∈ leaves, q^(N-Q) ∣ x)
    (count : leaves.sum = (q^e*u :: xs).sum) :
    N-e ≤ Q := by
  by_cases hgood : N-e ≤ Q
  · exact hgood
  exfalso
  have h := sum_dvd _ _ hl
  rw [count] at h
  exact head_exact q e u hq hu xs hxs
    (Nat.dvd_trans (Nat.pow_dvd_pow q (by omega : e+1 ≤ N-Q)) h)

def tri : Nat → Nat
  | 0 => 0
  | k+1 => tri k+k

def saved (t : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => saved t k+(t-(k+1))

theorem triangular (t m : Nat) : saved t m + tri (t-m) = tri t := by
  induction m with
  | zero => simp [saved]
  | succ m ih =>
    by_cases h : t ≤ m
    · have a : t-m=0 := by omega
      have b : t-(m+1)=0 := by omega
      simp [saved, a, b, tri] at ih ⊢
      exact ih
    · have a : t-m=(t-(m+1))+1 := by omega
      rw [a,tri] at ih
      simp only [saved]
      omega

def quota (n t : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => quota n t k+(n-(t-(k+1)))

theorem costs (n t m : Nat) (ht : t≤n) :
    quota n t m + saved t m = m*n := by
  induction m with
  | zero => simp [quota,saved]
  | succ m ih =>
    rw [Nat.succ_mul]
    simp only [quota,saved]
    omega

theorem upper (n t m : Nat) (ht : t≤n) (hm : t≤m) :
    quota n t m = m*n - tri t := by
  have a := triangular t m
  have b := costs n t m ht
  have k : t-m=0 := by omega
  rw [k,tri,Nat.add_zero] at a
  omega

theorem tri_formula (t : Nat) : 2*tri t=t*(t-1) := by
  induction t with
  | zero => simp [tri]
  | succ t ih =>
    cases t with
    | zero => decide
    | succ t =>
      simp only [tri, Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add,
        Nat.one_mul,Nat.mul_one] at ih ⊢
      omega

-- Padded cost record in reverse (remaining rows); unqueried rows cost zero.
def admissible (n t : Nat) : List Nat → Prop
  | [] => True
  | a::as => a ≤ n-(t-(as.length+1)) ∧ admissible n t as

theorem path_cost (n t : Nat) (xs : List Nat) (h : admissible n t xs) :
    xs.sum ≤ quota n t xs.length := by
  induction xs with
  | nil => simp [quota]
  | cons a as ih =>
    have ha : a ≤ n-(t-(as.length+1)) := h.1
    have hb := ih h.2
    simp only [List.sum_cons,List.length_cons,quota]
    omega

theorem budget (n t m : Nat) (ht : t≤n) (hm : t≤m)
    (xs : List Nat) (h : admissible n t xs) (hlen : xs.length=m) :
    xs.sum ≤ m*n-tri t := by
  have h' := path_cost n t xs h
  rw [hlen,upper n t m ht hm] at h'
  exact h'

/- Normalized row-count recurrence for ranks, over the integer cardinality q.
The geometric meaning of the recurrence follows by choosing the next row
inside or outside the existing span. -/
def normal (q : Int) (n : Nat) : Nat → Nat → Int
  | _,0 => 1
  | 0,_+1 => 0
  | m+1,r+1 => q^(r+1)*normal q n m (r+1)+(q^(n-r)-1)*normal q n m r

def raw (q : Int) (n : Nat) : Nat → Nat → Int
  | _,0 => 1
  | 0,_+1 => 0
  | m+1,r+1 => q^(r+1)*raw q n m (r+1)+(q^n-q^r)*raw q n m r

theorem normal_factor (q : Int) (n m r : Nat) (hr : r≤n) :
    raw q n m r = q^(tri r)*normal q n m r := by
  induction m generalizing r with
  | zero => cases r <;> simp [raw,normal,tri]
  | succ m ih =>
    cases r with
    | zero => simp [raw,normal,tri]
    | succ r =>
      have hq : q^n = q^r*q^(n-r) := by
        rw [← Int.pow_add]
        congr 1
        omega
      simp only [raw,normal,tri]
      rw [ih (r+1) hr,ih r (by omega),hq]
      have diff : q^r*q^(n-r)-q^r = q^r*(q^(n-r)-1) := by rw [Int.mul_sub,Int.mul_one]
      rw [diff]
      simp only [tri,Int.pow_add,Int.mul_add]
      ac_rfl

theorem pow_mod (q : Int) (k : Nat) : q^(k+1)%q=0 := by
  rw [Int.pow_succ,Int.mul_emod]
  simp

theorem norm_mod (q : Int) (n m r : Nat) (hm : r≤m) (hn : r≤n) :
    normal q n m r % q = ((-1:Int)^r)%q := by
  induction m generalizing r with
  | zero =>
    have e : r=0 := by omega
    subst r
    simp [normal]
  | succ m ih =>
    cases r with
    | zero => simp [normal]
    | succ r =>
      have e : n-r=(n-r-1)+1 := by omega
      have z : (q^(n-r)-1)%q = (-1:Int)%q := by
        rw [Int.sub_emod,e,pow_mod]
        have h := (Int.sub_emod 0 1 q).symm
        simpa using h
      simp only [normal]
      rw [Int.add_emod,Int.mul_emod (q^(r+1)),pow_mod,Int.zero_mul,Int.zero_emod,
          Int.zero_add,Int.emod_emod,Int.mul_emod,z,ih r (by omega) (by omega),
          Int.pow_succ,Int.mul_emod]
      rw [Int.mul_comm]
      simp only [Int.emod_emod]
      exact (Int.mul_emod ((-1:Int)^r) (-1) q).symm

#print axioms normal_factor
#print axioms norm_mod
#print axioms head_exact
#print axioms lower
#print axioms triangular
#print axioms costs
#print axioms upper
#print axioms tri_formula
#print axioms budget
end AdaptiveRank




