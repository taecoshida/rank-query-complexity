import Std

namespace MDTP.Decision
inductive Tree (X K β : Type) where
  | leaf (value : β) : Tree X K β
  | query (question : X → K) (answers : K → Tree X K β) : Tree X K β

def Tree.run : Tree X K β → X → β
  | .leaf b, _ => b
  | .query q next, x => (next (q x)).run x

def Tree.cost : Tree X K β → X → Nat
  | .leaf _, _ => 0
  | .query q next, x => (next (q x)).cost x + 1

def Tree.valid (allowed : (X → K) → Prop) : Tree X K β → Prop
  | .leaf _ => True
  | .query q next => allowed q ∧ ∀ k, (next k).valid allowed

def Tree.depthLE : Tree X K β → Nat → Prop
  | .leaf _, _ => True
  | .query _ _, 0 => False
  | .query _ next, d+1 => ∀ k, (next k).depthLE d

end MDTP.Decision
