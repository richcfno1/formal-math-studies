import Project
namespace Tangrams
open List Sum
variable {α β : Type} {u : List α} {v : List β}
  {x z y : List (α ⊕ β)} {k : ℕ}

def weave : List α → List β → List (α ⊕ β)
  | a::s,b::t => inl a :: inr b :: weave s t
  | _,_ => []

@[simp] theorem no_right (a : α) (x : List (α ⊕ β)) :
    (inl a :: x).filterMap getRight? = x.filterMap getRight? := rfl

@[simp] theorem no_left (b : β) (x : List (α ⊕ β)) :
    (inr b :: x).filterMap getLeft? = x.filterMap getLeft? := rfl

theorem recover (h : u.length = v.length) :
    (weave u v).filterMap getLeft? = u ∧ (weave u v).filterMap getRight? = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨rfl,rfl⟩
    | cons => simp at h
  | cons a s ih =>
    cases v with
    | nil => simp at h
    | cons b t =>
      obtain ⟨d,e⟩ := ih (v:=t) (by simpa using h)
      simp [weave,d,e]

theorem two_tracks (z : List (α ⊕ β)) :
    z.length = (z.filterMap getLeft?).length + (z.filterMap getRight?).length := by
  induction z with
  | nil => rfl
  | cons c w ih =>
    cases c <;> simp [ih] <;> omega

def Balanced (p : List (α ⊕ β)) :=
  (p.filterMap getRight?).length ≤ (p.filterMap getLeft?).length ∧
  (p.filterMap getLeft?).length ≤ (p.filterMap getRight?).length + 1

theorem take_balance (u : List α) (v : List β) (i : ℕ) : Balanced ((weave u v).take i) := by
  induction u generalizing v i with
  | nil => simp [Balanced,weave]
  | cons a s ih =>
    cases v with
    | nil => simp [Balanced,weave]
    | cons b t =>
      cases i with
      | zero => simp [Balanced]
      | succ n =>
        cases n with
        | zero => simp [Balanced,weave]
        | succ j => simpa [Balanced,weave] using ih t j

theorem prefix_balance (e : weave u v = x ++ y) : Balanced x := by
  have h := take_balance u v x.length
  simpa [e] using h

/-- Each nonempty forbidden factor has nonempty projections of the same length. -/
theorem equal_tracks (e : weave u v = x ++ z ++ y) (h : HasCuts k z) :
    (z.filterMap getLeft?).length = (z.filterMap getRight?).length ∧
      HasCuts k (z.filterMap getLeft?) ∧ HasCuts k (z.filterMap getRight?) := by
  have a := prefix_balance e
  rw [append_assoc] at e
  have b := prefix_balance e
  simp only [Balanced,filterMap_append,length_append] at a b
  have c := h.projection_even getLeft?
  have d := h.projection_even getRight?
  have pos : z.length ≠ 0 := mt length_eq_zero_iff.mp h.nonempty
  have f := two_tracks z
  refine ⟨by omega,?_,?_⟩
  · rcases h.projects getLeft? with g | g
    · have := congrArg length g
      simp only [length_nil] at this
      omega
    exact g
  · rcases h.projects getRight? with g | g
    · have := congrArg length g
      simp only [length_nil] at this
      omega
    exact g

end Tangrams
