import Decision

namespace MDTP.Decision
variable {X K β : Type}

def batch : {n : Nat} → (Fin n → X → K) → ((Fin n → K) → Tree X K β) → Tree X K β
  | 0, _, cont => cont Fin.elim0
  | _n+1, qs, cont => .query (qs 0) (fun a => batch (fun i => qs i.succ) (fun v => cont (Fin.cases a v)))

theorem reconstruct {n : Nat} (v : Fin (n+1) → K) : Fin.cases (v 0) (fun i => v i.succ) = v := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i <;> rfl

theorem batch_run {n : Nat} (qs : Fin n → X → K) (cont : (Fin n → K) → Tree X K β) (x : X) :
    (batch qs cont).run x = (cont (fun i => qs i x)).run x := by
  induction n with
  | zero =>
    have e : (Fin.elim0 : Fin 0 → K) = fun i => qs i x := by funext i; exact Fin.elim0 i
    simp only [batch,e]
  | succ n ih =>
    simp only [batch,Tree.run,ih]
    have e := reconstruct (fun i => qs i x)
    exact congrArg (fun v => (cont v).run x) e

theorem batch_valid {n : Nat} (qs : Fin n → X → K) (cont : (Fin n → K) → Tree X K β)
    (allowed : (X → K) → Prop) (hq : ∀ i, allowed (qs i)) (hc : ∀ v, (cont v).valid allowed) :
    (batch qs cont).valid allowed := by
  induction n with
  | zero => exact hc _
  | succ n ih =>
    simp only [batch,Tree.valid]
    exact ⟨hq 0, fun a => ih _ _ (fun i => hq i.succ) (fun v => hc _)⟩

theorem batch_depth {n : Nat} (qs : Fin n → X → K) (cont : (Fin n → K) → Tree X K β)
    (d : Nat) (hc : ∀ v, (cont v).depthLE d) :
    (batch qs cont).depthLE (d+n) := by
  induction n with
  | zero => exact hc _
  | succ n ih =>
    simp only [batch,Nat.add_succ,Tree.depthLE]
    exact fun a => ih _ _ (fun v => hc _)

theorem depthLE_mono {tree : Tree X K β} {d e : Nat}
    (hd : tree.depthLE d) (h : d ≤ e) : tree.depthLE e := by
  induction d generalizing tree e with
  | zero =>
    cases tree with
    | leaf => trivial
    | query q next => exact False.elim hd
  | succ d ih =>
    cases tree with
    | leaf => trivial
    | query q next =>
      cases e with
      | zero => omega
      | succ e =>
        exact fun k => ih (hd k) (by omega)

theorem cost_le_depth {tree : Tree X K β} {d : Nat}
    (hd : tree.depthLE d) (x : X) : tree.cost x ≤ d := by
  induction d generalizing tree with
  | zero =>
    cases tree with
    | leaf => exact Nat.le_refl 0
    | query q next => exact False.elim hd
  | succ d ih =>
    cases tree with
    | leaf => exact Nat.zero_le _
    | query q next =>
      have h := ih (hd (q x))
      change (next (q x)).cost x + 1 ≤ d+1
      omega
end MDTP.Decision

