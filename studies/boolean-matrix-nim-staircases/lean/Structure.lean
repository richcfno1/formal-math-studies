import Pairs

namespace MatrixNim
open Finset
noncomputable section
open scoped Classical

variable {V : Type} [DecidableEq V] {s t : Finset V} {E : V → V → Prop} {p : V → V} {x y : V}

variable {side : V → Bool}

abbrev Label (V : Type) := Bool × Finset V

variable {K : V → Label V}

def bag (s : Finset V) (K : V → Label V) (k : Label V) : Finset V :=
  s.filter fun x => K x = k

def Full (E : V → V → Prop) (s : Finset V) (K : V → Label V) (x : V) : Prop :=
  ∀ a ∈ s, K a = K x → ∀ b ∈ s, E a b → ∀ y ∈ s, K y = K b → E x y

def Thick (E : V → V → Prop) (side : V → Bool) (s : Finset V) : Prop :=
  ∃ K : V → Label V, (∀ x ∈ s, (K x).1 = side x) ∧
    ∀ k, Balance (bag s K k) (Full E s K)

def Nested (E : V → V → Prop) (side : V → Bool) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, side x = side y →
    (∀ z ∈ s, E x z → E y z) ∨ (∀ z ∈ s, E y z → E x z)

theorem pack (tag : ∀ x ∈ s, (K x).1 = side x)
    (h : ∀ k, Balance (bag s K k) (Full E s K)) :
    ∃ p, Match side s p ∧ ∀ x ∈ s, K (p x) = K x ∧ (Full E s K x ∨ Full E s K (p x)) := by
  have choices := fun k => (h k).pair
  choose q hq using choices
  let p := fun x => q (K x) x
  have f (x : V) (a : x ∈ s) :
      p x ∈ s ∧ K (p x) = K x ∧ p (p x) = x ∧ p x ≠ x ∧ (Full E s K x ∨ Full E s K (p x)) := by
    obtain ⟨m,i,n,g⟩ := hq (K x) x (mem_filter.mpr ⟨a,rfl⟩)
    obtain ⟨u,e⟩ := mem_filter.mp m
    refine ⟨u,e,?_,n,g⟩
    unfold p
    rw [e,i]
  refine ⟨p, ⟨fun _ a => (f _ a).1, fun _ a => (f _ a).2.2.1, fun _ a => (f _ a).2.2.2.1, ?_⟩,
    fun x a => ⟨(f x a).2.1, (f x a).2.2.2.2⟩⟩
  intro x a
  rw [← tag (p x) (f x a).1, ← tag x a, (f x a).2.1]

theorem thick_sufficient (B : Board E side) (h : Thick E side s) : Defended E side s := by
  obtain ⟨K,tag,d⟩ := h
  obtain ⟨p,f,hp⟩ := pack tag d
  refine ⟨p,f,local_sufficient B f ?_⟩
  intro x a y b e
  rcases (hp y b).2 with g | g
  · exact .inl (B.symm (g y b rfl x a (B.symm e) _ (f.mem a) (hp x a).1))
  · exact .inr (B.symm (g y b (hp y b).1.symm x a (B.symm e) _ (f.mem a) (hp x a).1))

def signature (E : V → V → Prop) (side : V → Bool) (s : Finset V) (p : V → V)
    (x : V) : Label V :=
  (side x, s.filter (fun y => E x y ∨ E x (p y)))

omit [DecidableEq V] in
theorem see {a b : V} (eq : signature E side s p a = signature E side s p x)
    (u : b ∈ s) (e : E a b) : E x b ∨ E x (p b) := by
  have h : b ∈ (signature E side s p a).2 := mem_filter.mpr ⟨u, .inl e⟩
  rw [eq] at h
  exact (mem_filter.mp h).2

omit [DecidableEq V] in
theorem mate_tag (f : Match side s p) (r : Block E s p) (a : x ∈ s) :
    signature E side s p (p x) = signature E side s p x := by
  apply Prod.ext (f.side_eq a)
  ext y
  simp only [signature,mem_filter]
  constructor
  · rintro ⟨b,e⟩
    refine ⟨b,?_⟩
    rcases e with e | e
    · simpa [f.inv a] using r (p x) (f.mem a) y b e
    · simpa [f.inv a,f.inv b,or_comm] using r (p x) (f.mem a) (p y) (f.mem b) e
  · rintro ⟨b,e⟩
    refine ⟨b,?_⟩
    rcases e with e | e
    · exact r x a y b e
    · simpa [f.inv b,or_comm] using r x a (p y) (f.mem b) e

omit [DecidableEq V] in
theorem cover (B : Board E side) (f : Match side s p) (r : Block E s p)
    {a b : V} (hx : x ∈ s) (hb : b ∈ s)
    (l : signature E side s p a = signature E side s p x)
    (e : E a b) (d : signature E side s p y = signature E side s p b) :
    E x y ∨ E (p x) y := by
  have tag : ∃ z, E x z ∧ signature E side s p z = signature E side s p y := by
    rcases see l hb e with u | u
    · exact ⟨b,u,d.symm⟩
    · exact ⟨p b,u,(mate_tag f r hb).trans d.symm⟩
  obtain ⟨z,hz,g⟩ := tag
  rcases see g hx (B.symm hz) with w | w
  · exact .inl (B.symm w)
  · exact .inr (B.symm w)

omit [DecidableEq V] in
theorem half_full (B : Board E side) (h : Nested E side s)
    (f : Match side s p) (r : Block E s p) (a : x ∈ s) :
    Full E s (signature E side s p) x ∨ Full E s (signature E side s p) (p x) := by
  rcases h (p x) (f.mem a) x a (f.side_eq a) with u | u
  · left
    intro v _ l w b e z c d
    exact (cover B f r a b l e d).elim id (u z c)
  · right
    intro v _ l w b e z c d
    exact (cover B f r a b (l.trans (mate_tag f r a)) e d).elim (u z c) id

theorem thick_necessary (B : Board E side) (h : Nested E side s)
    (d : Defended E side s) : Thick E side s := by
  obtain ⟨p,f,w⟩ := d
  have r := (local_iff B f).mp w
  refine ⟨signature E side s p,fun _ _ => rfl,fun k => ?_⟩
  have m : Match side (bag s (signature E side s p) k) p := by
    constructor
    · intro x a
      obtain ⟨b,e⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨f.mem b, (mate_tag f r b).trans e⟩
    · intro _ a; exact f.inv (mem_filter.mp a).1
    · intro _ a; exact f.diff (mem_filter.mp a).1
    · intro _ a; exact f.side_eq (mem_filter.mp a).1
  exact m.balance (fun _ a => half_full B h f r (mem_filter.mp a).1)

theorem ferrers_criterion (B : Board E side) (h : Nested E side s) :
    Defended E side s ↔ Thick E side s :=
  ⟨thick_necessary B h, thick_sufficient B⟩

end
end MatrixNim
