import Packing

/-! An edge set S with a side map gives the graph on two centers and one
distinct leaf per edge. Embeddings are injective on the actual endpoints,
and must carry each unordered edge to an unordered edge of the next layer. -/
namespace Galaxy
open Finset
open scoped Classical
noncomputable section

variable {V : Type}

def active (side : V → Bool) (E : Finset V) : Set (Bool ⊕ V) :=
  {z | ∃ e ∈ E, z = Sum.inl (side e) ∨ z = Sum.inr e}

def Embeds (side : V → Bool) (E F : Finset V) :=
  ∃ f : (Bool ⊕ V) → (Bool ⊕ V), Set.InjOn f (active side E) ∧
    ∀ e ∈ E, ∃ t ∈ F,
      ({f (Sum.inl (side e)),f (Sum.inr e)} : Finset (Bool ⊕ V)) =
        {Sum.inl (side t),Sum.inr t}

def Mono (col : V → Bool) (E : Finset V) := ∃ i, ∀ e ∈ E, col e = i

def piece (side : V → Bool) (E : Finset V) (p : Bool) := E.filter (fun t => side t = p)
def Shape (side : V → Bool) (E : Finset V) (x y : ℕ) :=
  ∃ p, #(piece side E p) = x ∧ #(piece side E (!p)) = y

variable {side col : V → Bool} {E F S : Finset V} {x y u v : ℕ}

theorem inject {E F : Finset V} (h : #E ≤ #F) :
    ∃ f : V → V, Set.MapsTo f E F ∧ Set.InjOn f E := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card E ≤ Fintype.card F by simpa using h)
  let g : V → V := fun t => if ht : t ∈ E then f ⟨t,ht⟩ else t
  refine ⟨g,?_,?_⟩
  · intro t ht
    change t ∈ E at ht
    simp [g,ht]
  · intro t ht t' ht' e
    change t ∈ E at ht
    change t' ∈ E at ht'
    simp only [g,dite_eq_left ht,dite_eq_left ht'] at e
    exact congrArg Subtype.val (f.injective (Subtype.ext e))

theorem leaf_embedding {p q : Bool}
    (a : #(piece side E p) ≤ #(piece side F q))
    (b : #(piece side E (!p)) ≤ #(piece side F (!q))) :
    ∃ f : V → V, Set.InjOn f E ∧
      ∀ e ∈ E, f e ∈ F ∧ side (f e) = if side e = p then q else !q := by
  obtain ⟨g,r,s⟩ := inject a
  obtain ⟨h,t,u⟩ := inject b
  let f : V → V := fun e => if side e = p then g e else h e
  have left : ∀ e ∈ E, side e = p → e ∈ piece side E p :=
    fun _ he l => mem_filter.mpr ⟨he,l⟩
  have right : ∀ e ∈ E, side e ≠ p → e ∈ piece side E (!p) := by
    intro e he l
    exact mem_filter.mpr ⟨he,by cases p <;> cases r : side e <;> simp_all⟩
  have law : ∀ e ∈ E, f e ∈ F ∧ side (f e) = if side e = p then q else !q := by
    intro e he
    by_cases d : side e = p
    · simpa [f,d] using mem_filter.mp (r (left _ he d))
    · simpa [f,d] using mem_filter.mp (t (right _ he d))
  refine ⟨f,?_,law⟩
  intro e he e' he' eq
  have l := (law e he).2
  have m := (law e' he').2
  rw [eq] at l
  by_cases d : side e = p <;> by_cases d' : side e' = p
  · exact s (left _ he d) (left _ he' d') (by simpa [f,d,d'] using eq)
  · simp [d,d',m] at l
  · simp [d,d',m] at l
  · exact u (right _ he d) (right _ he' d') (by simpa [f,d,d'] using eq)

theorem Shape.embeds (a : Shape side E x y) (b : Shape side F u v) (i : x ≤ u) (j : y ≤ v) :
    Embeds side E F := by
  obtain ⟨p,rfl,rfl⟩ := a
  obtain ⟨q,rfl,rfl⟩ := b
  obtain ⟨f,h,law⟩ := leaf_embedding i j
  let g : Bool → Bool := fun z => if z = p then q else !q
  have t : Function.Injective g := by
    intro r s
    cases r <;> cases s <;> cases p <;> cases q <;> decide
  refine ⟨Sum.map g f,?_,?_⟩
  · rintro _ ⟨e,he,rfl|rfl⟩ _ ⟨e',he',rfl|rfl⟩ eq
    · exact congrArg Sum.inl (t (Sum.inl.inj eq))
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (h he he' (Sum.inr.inj eq))
  · intro e he
    obtain ⟨m,n⟩ := law e he
    refine ⟨_,m,?_⟩
    simp only [Sum.map_inl,Sum.map_inr,g,n]

theorem piece_sum (side : V → Bool) (E : Finset V) (p : Bool) :
    #(piece side E p) + #(piece side E (!p)) = #E := by
  have t : piece side E (!p) = E.filter (fun e => ¬side e = p) := by
    ext e
    simp only [piece,mem_filter]
    cases p <;> cases side e <;> simp
  rw [t]
  exact card_filter_add_card_filter_not ..

theorem Shape.size (h : Shape side E x y) : #E = x+y := by
  obtain ⟨p,rfl,rfl⟩ := h
  exact (piece_sum side E p).symm

end
end Galaxy
