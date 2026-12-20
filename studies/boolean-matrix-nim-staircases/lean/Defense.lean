import Matrix

namespace MatrixNim
open Finset
noncomputable section
open scoped Classical

variable {V : Type} [DecidableEq V] {s t : Finset V} {E : V → V → Prop} {p : V → V} {x y : V}

variable {side : V → Bool}

structure Match (side : V → Bool) (s : Finset V) (p : V → V) : Prop where
  mem : ∀ ⦃x⦄, x ∈ s → p x ∈ s
  inv : ∀ ⦃x⦄, x ∈ s → p (p x) = x
  diff : ∀ ⦃x⦄, x ∈ s → p x ≠ x
  side_eq : ∀ ⦃x⦄, x ∈ s → side (p x) = side x

def Block (E : V → V → Prop) (s : Finset V) (p : V → V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, E x y → E (p x) y ∨ E (p x) (p y)

def dropPair (s : Finset V) (p : V → V) (x : V) :=
  (s.erase x).erase (p x)

inductive History (E : V → V → Prop) (s : Finset V) (p : V → V) : Finset V → Prop
  | start : History E s p s
  | round {t : Finset V} {x : V} (hist : History E s p t)
      (first : Live E t x) (reply : Live E (t.erase x) (p x)) :
      History E s p (dropPair t p x)

def Works (E : V → V → Prop) (s : Finset V) (p : V → V) : Prop :=
  ∀ t, History E s p t → ∀ x, Live E t x → Live E (t.erase x) (p x)

def Defended (E : V → V → Prop) (side : V → Bool) (s : Finset V) : Prop :=
  ∃ p, Match side s p ∧ Works E s p

theorem drop_lt (p : V → V) (h : x ∈ s) : (dropPair s p x).card < s.card :=
  Nat.lt_of_le_of_lt (card_le_card (erase_subset _ _)) (card_erase_lt_of_mem h)

theorem Match.drop (h : Match side s p) (a : x ∈ s) : Match side (dropPair s p x) p := by
  constructor
  · intro y v
    simp only [dropPair,mem_erase] at *
    have := h.mem v.2.2
    have := h.inv v.2.2
    have := h.inv a
    grind
  · intro y v; exact h.inv ((mem_erase.mp (mem_erase.mp v).2).2)
  · intro y v; exact h.diff ((mem_erase.mp (mem_erase.mp v).2).2)
  · intro y v; exact h.side_eq ((mem_erase.mp (mem_erase.mp v).2).2)

theorem History.sub (h : History E s p t) : t ⊆ s := by
  induction h with
  | start => exact fun _ v => v
  | round _ _ _ ih => exact fun _ v => ih (mem_erase.mp (mem_erase.mp v).2).2

theorem History.matching (h : History E s p t) (f : Match side s p) :
    Match side t p := by
  induction h with
  | start => exact f
  | round _ l _ ih => exact ih.drop l.1

theorem local_sufficient (B : Board E side) (f : Match side s p)
    (r : Block E s p) : Works E s p := by
  intro t h x l
  have ft := h.matching f
  obtain ⟨a,y,b,e⟩ := l
  have d := B.across e
  refine ⟨mem_erase.mpr ⟨ft.diff a, ft.mem a⟩, ?_⟩
  rcases r x (h.sub a) y (h.sub b) e with u | u
  · exact ⟨y, mem_erase.mpr ⟨by grind,b⟩, u⟩
  · have := ft.side_eq b
    exact ⟨p y, mem_erase.mpr ⟨by grind,ft.mem b⟩, u⟩

theorem winning (r : Works E s p) {t : Finset V} (h : History E s p t) : gr E t = 0 := by
  rw [gr_zero]
  intro x a z
  have l := r t h x a
  exact (gr_zero.mp z) _ l (winning r (.round h a l))
termination_by t.card
decreasing_by exact drop_lt _ a.1

theorem defended_zero {side : V → Bool} (h : Defended E side s) : gr E s = 0 := by
  obtain ⟨p,_,r⟩ := h
  exact winning r .start

/-- Keep an edge x-y alive. A reply p x on a different column pair lets us
play that column pair first and descend to a smaller history. -/
theorem local_descent (B : Board E side) (f : Match side s p)
    (r : Works E s p) (e : E x y) {t : Finset V} (h : History E s p t)
    (a : x ∈ t) (b : y ∈ t) : E (p x) y ∨ E (p x) (p y) := by
  have ft := h.matching f
  obtain ⟨_,z,k,d⟩ := r t h x ⟨a,y,b,e⟩
  by_cases eq : z = y
  · exact Or.inl (eq ▸ d)
  by_cases eq' : z = p y
  · exact Or.inr (eq' ▸ d)
  have v := (mem_erase.mp k).2
  have l : Live E t z := ⟨v, p x, ft.mem a, B.symm d⟩
  have ax : x ∈ dropPair t p z := by
    have := ft.side_eq v
    have := ft.side_eq a
    have := B.across d
    simp only [dropPair,mem_erase]
    grind
  have by' : y ∈ dropPair t p z := by
    have := ft.inv v
    simp only [dropPair,mem_erase]
    grind
  exact local_descent B f r e (.round h l (r t h z l)) ax by'
termination_by t.card
decreasing_by exact drop_lt _ v

theorem local_iff (B : Board E side) (f : Match side s p) :
    Works E s p ↔ Block E s p :=
  ⟨fun r _ a _ b e => local_descent B f r e .start a b, local_sufficient B f⟩

theorem block_zero (B : Board E side) (f : Match side s p) (r : Block E s p) :
    gr E s = 0 := defended_zero ⟨p,f,local_sufficient B f r⟩

end
end MatrixNim
