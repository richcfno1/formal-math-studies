import USP.Defs

/-!
Every possible input triple has six private vertices. A nonedge has
only its two private off-triples. At an edge either both off-triples or
the three on-triples are used. The vertex universe does not depend on
the edge predicate.
-/

namespace SUSP
variable {I : Type}

abbrev Gadget (I : Type) := I ⊕ ((I × I × I) × Bool)

private abbrev fresh (a b c : I) (t : Bool) : Gadget I :=
  .inr ((a,b,c),t)

private abbrev old (a : I) : Gadget I := .inl a

private inductive Links (E D : Edges I) : Edges (Gadget I) where
  | off (a b c : I) (t : Bool) (h : D a b c) :
    Links E D (fresh a b c t) (fresh a b c t) (fresh a b c t)
  | onX (a b c : I) (h : E a b c) :
    Links E D (old a) (fresh a b c false) (fresh a b c true)
  | onY (a b c : I) (h : E a b c) :
    Links E D (fresh a b c true) (old b) (fresh a b c false)
  | onZ (a b c : I) (h : E a b c) :
    Links E D (fresh a b c false) (fresh a b c true) (old c)

def linearize (E : Edges I) : Edges (Gadget I)
  | .inl a, .inr ((i,j,k),t), .inr w =>
    a = i ∧ t = false ∧ w = ((i,j,k),true) ∧ E i j k
  | .inr ((i,j,k),t), .inl b, .inr w =>
    j = b ∧ t = true ∧ w = ((i,j,k),false) ∧ E i j k
  | .inr ((i,j,k),t), .inr w, .inl c =>
    k = c ∧ t = false ∧ w = ((i,j,k),true) ∧ E i j k
  | .inr v, .inr w, .inr u => v = w ∧ w = u
  | _, _, _ => False

instance linearize_decidable (E : Edges I) [DecidableEq I]
    [∀ i j k, Decidable (E i j k)] (u v w : Gadget I) :
    Decidable (linearize E u v w) := by
  rcases u with a | ⟨⟨i,j,k⟩,p⟩ <;>
    rcases v with b | ⟨⟨l,m,n⟩,q⟩ <;>
    rcases w with c | ⟨⟨x,y,z⟩,r⟩ <;> unfold linearize <;> infer_instance

theorem describe {E : Edges I} {u v w : Gadget I}
    (h : linearize E u v w) : Links E (fun _ _ _ => True) u v w := by
  rcases u with a | ⟨⟨i,j,k⟩,p⟩ <;>
    rcases v with b | ⟨⟨l,m,n⟩,q⟩ <;>
    rcases w with c | ⟨⟨x,y,z⟩,r⟩ <;> simp [linearize] at h
  · rcases h with ⟨rfl, rfl, ⟨⟨rfl,rfl,rfl⟩,rfl⟩,h⟩
    exact .onX _ _ _ h
  · rcases h with ⟨rfl, rfl, ⟨⟨rfl,rfl,rfl⟩,rfl⟩,h⟩
    exact .onY _ _ _ h
  · rcases h with ⟨rfl, rfl, ⟨⟨rfl,rfl,rfl⟩,rfl⟩,h⟩
    exact .onZ _ _ _ h
  · rcases h with ⟨⟨⟨rfl,rfl,rfl⟩,rfl⟩,⟨⟨rfl,rfl,rfl⟩,rfl⟩⟩
    exact .off _ _ _ _ trivial

theorem linearize_linear (E : Edges I) : Linear (linearize E) := by
  constructor <;> intro i j k l h g <;>
    have h' := describe h <;> have g' := describe g <;>
    cases h' <;> cases g' <;> rfl

theorem expand {E M : Edges I} (h : Perfect E M) :
    Perfect (linearize E) (Links M (fun a b c => ¬ M a b c)) := by
  constructor
  · intro x y z e
    cases e with
    | off => exact ⟨rfl,rfl⟩
    | onX _ _ _ m | onY _ _ _ m | onZ _ _ _ m => exact ⟨rfl,rfl,rfl,h.sub m⟩
  · rintro (a | ⟨⟨a,b,c⟩,t⟩)
    · obtain ⟨b,c,m⟩ := h.coverX a
      exact ⟨_,_,.onX _ _ _ m⟩
    by_cases m : M a b c
    · cases t
      · exact ⟨_,_,.onZ _ _ _ m⟩
      · exact ⟨_,_,.onY _ _ _ m⟩
    exact ⟨_,_,.off _ _ _ _ m⟩
  · rintro (b | ⟨⟨a,b,c⟩,t⟩)
    · obtain ⟨a,c,m⟩ := h.coverY b
      exact ⟨_,_,.onY _ _ _ m⟩
    by_cases m : M a b c
    · cases t
      · exact ⟨_,_,.onX _ _ _ m⟩
      · exact ⟨_,_,.onZ _ _ _ m⟩
    exact ⟨_,_,.off _ _ _ _ m⟩
  · rintro (c | ⟨⟨a,b,c⟩,t⟩)
    · obtain ⟨a,b,m⟩ := h.coverZ c
      exact ⟨_,_,.onZ _ _ _ m⟩
    by_cases m : M a b c
    · cases t
      · exact ⟨_,_,.onY _ _ _ m⟩
      · exact ⟨_,_,.onX _ _ _ m⟩
    exact ⟨_,_,.off _ _ _ _ m⟩
  · intro x y z y' z' e f
    cases e <;> cases f <;> try (first | exact ⟨rfl,rfl⟩ | contradiction)
    rename_i m _ _ m'
    obtain ⟨rfl,rfl⟩ := h.uniqX m m'
    exact ⟨rfl,rfl⟩
  · intro x y z x' z' e f
    cases e <;> cases f <;> try (first | exact ⟨rfl,rfl⟩ | contradiction)
    rename_i m _ _ m'
    obtain ⟨rfl,rfl⟩ := h.uniqY m m'
    exact ⟨rfl,rfl⟩
  · intro x y z x' y' e f
    cases e <;> cases f <;> try (first | exact ⟨rfl,rfl⟩ | contradiction)
    rename_i m _ _ m'
    obtain ⟨rfl,rfl⟩ := h.uniqZ m m'
    exact ⟨rfl,rfl⟩

/-- The absence of the false off-triple forces all three on-triples.
    Conversely each on-triple excludes this same off-triple. -/
private def contract (M : Edges (Gadget I)) : Edges I :=
  fun a b c => ¬ M (fresh a b c false) (fresh a b c false) (fresh a b c false)

theorem onX {E : Edges I} {M : Edges (Gadget I)}
    (h : Perfect (linearize E) M) {a b c : I} :
    contract M a b c ↔ M (old a) (fresh a b c false) (fresh a b c true) := by
  constructor
  · intro n
    obtain ⟨u,w,e⟩ := h.coverY (fresh a b c false)
    cases describe (h.sub e) with
    | off => exact False.elim (n e)
    | onX => exact e
  · intro e noff
    cases (h.uniqY e noff).1

theorem onY {E : Edges I} {M : Edges (Gadget I)}
    (h : Perfect (linearize E) M) {a b c : I} :
    contract M a b c ↔ M (fresh a b c true) (old b) (fresh a b c false) := by
  constructor
  · intro n
    obtain ⟨u,v,e⟩ := h.coverZ (fresh a b c false)
    cases describe (h.sub e) with
    | off => exact False.elim (n e)
    | onY => exact e
  · intro e noff
    cases (h.uniqZ e noff).2

theorem onZ {E : Edges I} {M : Edges (Gadget I)}
    (h : Perfect (linearize E) M) {a b c : I} :
    contract M a b c ↔ M (fresh a b c false) (fresh a b c true) (old c) := by
  constructor
  · intro n
    obtain ⟨v,w,e⟩ := h.coverX (fresh a b c false)
    cases describe (h.sub e) with
    | off => exact False.elim (n e)
    | onZ => exact e
  · intro e noff
    cases (h.uniqX e noff).2

theorem shrink {E : Edges I} {M : Edges (Gadget I)}
    (h : Perfect (linearize E) M) : Perfect E (contract M) := by
  constructor
  · intro a b c n
    exact (h.sub ((onX h).mp n)).2.2.2
  · intro a
    obtain ⟨v,w,e⟩ := h.coverX (old a)
    cases describe (h.sub e)
    exact ⟨_,_,(onX h).mpr e⟩
  · intro b
    obtain ⟨u,w,e⟩ := h.coverY (old b)
    cases describe (h.sub e)
    exact ⟨_,_,(onY h).mpr e⟩
  · intro c
    obtain ⟨u,v,e⟩ := h.coverZ (old c)
    cases describe (h.sub e)
    exact ⟨_,_,(onZ h).mpr e⟩
  · intro x y z y' z' e f
    have hu := (h.uniqX ((onX h).mp e) ((onX h).mp f)).1
    simpa [fresh] using hu
  · intro x y z x' z' e f
    have hu := (h.uniqY ((onY h).mp e) ((onY h).mp f)).1
    simpa [fresh] using hu
  · intro x y z x' y' e f
    have hu := (h.uniqZ ((onZ h).mp e) ((onZ h).mp f)).1
    simpa [fresh] using hu

theorem linearize_iff (E : Edges I) : HasPM (linearize E) ↔ HasPM E := by
  constructor
  · rintro ⟨_,h⟩
    exact ⟨_,shrink h⟩
  · rintro ⟨_,h⟩
    exact ⟨_,expand h⟩

end SUSP
