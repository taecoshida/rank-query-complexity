import RankMatrices

/-! The rank used in this folder equals the least number of actual columns
generating the columns. The minimizing list can be chosen independent. -/
namespace MDTP.Comparisons
open Lean.Grind
variable {I J K : Type} [Field K] {m n r : Nat}

/-- All finite linear combinations of a fixed ordered list. -/
inductive Span : List (I → K) → (I → K) → Prop where
  | nil : Span [] (fun _ => 0)
  | cons {xs v} (x : I → K) (a : K) (h : Span xs v) :
      Span (x :: xs) (fun i => a * x i + v i)

theorem head_span {x v : I → K} {xs} (h : Span (x::xs) v) :
    ∃ (a : K) (w : I → K), Span xs w ∧ v = (fun i => a * x i + w i) := by
  cases h with
  | cons _ a hw => exact ⟨a,_,hw,rfl⟩

theorem Span.minus {xs : List (I → K)} {v w} (hv : Span xs v) (hw : Span xs w) (a : K) :
    Span xs (fun i => v i - a * w i) := by
  induction hv generalizing w with
  | nil =>
    cases hw
    have e : (fun _ : I => (0 : K) - a * 0) = (fun _ => 0) := by funext; grind
    rw [e]
    exact .nil
  | @cons xs u x b hu ih =>
    obtain ⟨c,z,hz,e⟩ := head_span hw
    subst w
    have eq : (fun i => b * x i + u i - a * (c * x i + z i)) =
        (fun i => (b - a*c) * x i + (u i - a * z i)) := by funext; grind
    rw [eq]
    exact .cons x _ (ih hz)

theorem Span.exchange {x v w : I → K} {xs} (hv : Span (x::xs) v) (hn : ¬Span xs v)
    (hw : Span (x::xs) w) : Span (v::xs) w := by
  obtain ⟨a,u,hu,e⟩ := head_span hv
  obtain ⟨b,z,hz,f⟩ := head_span hw
  subst v w
  have ha : a ≠ 0 := by
    intro h
    apply hn
    have he : (fun i => a * x i + u i) = u := by funext; grind
    rw [he]
    exact hu
  have eq : (fun i => b * x i + z i) =
      (fun i => (b / a) * (a * x i + u i) + (z i - (b / a) * u i)) := by funext; grind
  rw [eq]
  exact .cons _ _ (hz.minus hu _)

theorem Span.shift {x v : I → K} {xs ys} (h : Span (x :: (xs ++ ys)) v) :
    Span (xs ++ (x::ys)) v := by
  induction xs generalizing v with
  | nil => exact h
  | cons y xs ih =>
    obtain ⟨a,u,hu,e⟩ := head_span h
    obtain ⟨b,z,hz,f⟩ := head_span hu
    subst v u
    have he : (fun i => a * x i + (b * y i + z i)) =
        (fun i => b * y i + (a * x i + z i)) := by funext; grind
    rw [he]
    exact .cons y b (ih (.cons x a hz))

def col (A : Mat I J K) (j : J) : I → K := fun i => A i j
def Generates (A : Mat I J K) (xs : List (I → K)) := ∀ j, Span xs (col A j)

theorem Factors.span {A : Mat I J K} (h : Factors r A) :
    ∃ xs, xs.length = r ∧ Generates A xs := by
  induction h with
  | nil => exact ⟨[],rfl,fun _ => .nil⟩
  | @cons r A x y _ ih =>
    obtain ⟨xs,hl,hs⟩ := ih
    refine ⟨x::xs,by simp [hl],?_⟩
    intro j
    have e : col (fun i j => x i * y j + A i j) j =
      (fun i => y j * x i + col A j i) := by funext; unfold col; grind
    rw [e]
    exact .cons x (y j) (hs j)

theorem Generates.factors {A : Mat I J K} {xs} (h : Generates A xs) : Factors xs.length A := by
  induction xs generalizing A with
  | nil =>
    have hz : ∀ v : I → K, Span [] v → v = (fun _ => 0) := by
      intro v hv
      cases hv
      rfl
    have he : A = (fun _ _ => 0) := by
      funext i j
      exact congrFun (hz _ (h j)) i
    rw [he]
    exact .nil
  | cons x xs ih =>
    let a := fun j => Classical.choose (head_span (h j))
    let w := fun j => Classical.choose (Classical.choose_spec (head_span (h j)))
    let B := fun i j => w j i
    have hs : ∀ j, Span xs (w j) ∧ col A j = (fun i => a j * x i + w j i) :=
      fun j => Classical.choose_spec (Classical.choose_spec (head_span (h j)))
    have hb : Factors xs.length B := ih (A := B) (fun j => (hs j).1)
    have he : A = (fun i j => x i * a j + B i j) := by
      funext i j
      have h' := congrFun (hs j).2 i
      change A i j = a j * x i + w j i at h'
      unfold B
      grind
    rw [he]
    exact .cons x a hb

theorem actual_columns (A : Mat I J K) (xs ys : List (I → K))
    (h : Generates A (xs ++ ys)) :
    ∃ js : List J, js.length ≤ xs.length ∧ Generates A (js.map (col A) ++ ys) := by
  induction xs generalizing ys with
  | nil => exact ⟨[],Nat.le_refl _,h⟩
  | cons x xs ih =>
    by_cases he : Generates A (xs ++ ys)
    · obtain ⟨js,hl,hs⟩ := ih ys he
      exact ⟨js,by simp; omega,hs⟩
    · have ex : ∃ j, ¬Span (xs ++ ys) (col A j) := by
        apply Classical.byContradiction
        intro hn
        exact he fun j => Classical.byContradiction fun hu => hn ⟨j,hu⟩
      obtain ⟨j,hj⟩ := ex
      have hs : Generates A (xs ++ (col A j :: ys)) :=
        fun i => Span.shift ((h j).exchange hj (h i))
      obtain ⟨js,hl,hg⟩ := ih _ hs
      exact ⟨js ++ [j],by simp [hl],by simpa using hg⟩

/-- The least number of spanning columns equals the minimum outer product count. -/
theorem column_rank (A : Rect m n K) :
    (∃ js : List (Fin n), js.length = rank A ∧ Generates A (js.map (col A))) ∧
    (∀ xs, Generates A xs → rank A ≤ xs.length) := by
  have lo : ∀ xs, Generates A xs → rank A ≤ xs.length :=
    fun _ h => (spec A).2 _ h.factors
  obtain ⟨xs,he,hg⟩ := (spec A).1.span
  obtain ⟨js,hl,hs⟩ := actual_columns A xs [] (by simpa using hg)
  simp only [List.append_nil] at hs
  have hv := lo _ hs
  rw [List.length_map] at hv
  exact ⟨⟨js,by omega,hs⟩,lo⟩

def Independent : List (I → K) → Prop
  | [] => True
  | x :: xs => ¬Span xs x ∧ Independent xs

theorem dependent_shortens (xs : List (I → K)) (h : ¬Independent xs) :
    ∃ ys : List (I → K), ys.length < xs.length ∧ ∀ v, Span xs v → Span ys v := by
  induction xs with
  | nil => exact (h trivial).elim
  | cons x xs ih =>
    by_cases hx : Span xs x
    · refine ⟨xs,by simp,?_⟩
      intro v hv
      obtain ⟨a,u,hu,e⟩ := head_span hv
      have he : v = (fun i => u i - (-a) * x i) := by rw [e]; funext; grind
      rw [he]
      exact hu.minus hx _
    · obtain ⟨ys,hl,hs⟩ := ih (fun h' => h ⟨hx,h'⟩)
      refine ⟨x::ys,by simp [hl],?_⟩
      intro v hv
      obtain ⟨a,u,hu,e⟩ := head_span hv
      rw [e]
      exact .cons _ _ (hs _ hu)

theorem column_basis (A : Rect m n K) :
    ∃ js : List (Fin n), js.length = rank A ∧ Generates A (js.map (col A)) ∧
      Independent (js.map (col A)) := by
  obtain ⟨⟨js,hl,hg⟩,lo⟩ := column_rank A
  refine ⟨js,hl,hg,?_⟩
  apply Classical.byContradiction
  intro h
  obtain ⟨ys,hy,hs⟩ := dependent_shortens _ h
  rw [List.length_map] at hy
  have le := lo ys (fun j => hs _ (hg j))
  omega

#print axioms Span.exchange
#print axioms Generates.factors
#print axioms actual_columns
#print axioms column_rank
#print axioms column_basis
end MDTP.Comparisons
