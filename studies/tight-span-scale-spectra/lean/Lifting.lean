import Cones
import Line

namespace SpanScale
variable {X Y : Type} {D : MatrixOn X} {U : MatrixOn Y}
variable {e : ℝ} {F : Y → X → ℝ}

def Thin (D : MatrixOn X) (e : ℝ) :=
  ∀ a b c d, D a b + D c d ≤ max (D a c + D b d) (D a d + D b c) + e

def Leaves (U : MatrixOn Y) (e : ℝ) :=
  (∀ a : Y, ∃ b, a ≠ b) ∧
    ∀ a b c, a ≠ b → a ≠ c → U b c + 3*e < U a b + U a c

theorem cross_bound (ht : ∀ a, Tight D (F a)) (hb : Bounded U F) (a b : Y) (x y : X) :
    D x y ≤ F a x + F b y + U a b := by
  linarith [(ht a).1 x y,hb a b y]

/-- A witness facing one other leaf faces all other leaves, up to the defect. -/
theorem facing (hu : Law U) (he : 0 ≤ e) (htree : Thin D e)
    (h : Leaves U e) (ht : ∀ a, Tight D (F a)) (hb : Bounded U F)
    (hl : ∀ a b, ∃ x, F a x + U a b ≤ F b x)
    {a b : Y} (hab : a ≠ b) {x : X} (hx : F a x + U a b ≤ F b x)
    (c : Y) (hac : a ≠ c) : F a x + U a c ≤ F c x + e := by
  obtain ⟨u,v,hw⟩ := (directed (ht c)).mp (hl a c)
  obtain ⟨y,hy⟩ := (ht b).2 x
  have hh := htree u v x y
  rw [← max_add_add_right] at hh
  rcases le_max_iff.mp hh with H|H
  · linarith [(ht a).1 u x,cross_bound ht hb c b v y,hu.symm b c,h.2 a b c hab hac]
  · linarith [cross_bound ht hb a b u y,(ht c).1 v x]

theorem separate (hu : Law U) (htree : Thin D e) (h : Leaves U e)
    (ht : ∀ a, Tight D (F a)) (hb : Bounded U F)
    {a b : Y} (hab : a ≠ b) {x y : X}
    (hx : F a x + U a b ≤ F b x + e) (hy : F b y + U b a ≤ F a y + e) :
    F a x + F b y + U a b ≤ D x y + 3*e := by
  obtain ⟨u,hu'⟩ := (ht b).2 x
  obtain ⟨v,hv⟩ := (ht a).2 y
  have hh := htree x u y v
  rw [← max_add_add_right] at hh
  rcases le_max_iff.mp hh with H|H
  · linarith [cross_bound ht hb b a u v,hu.symm b a]
  · linarith [(ht a).1 x v,(ht b).1 u y,hu.symm b a,h.2 a b b hab hab,hu.diag b]

theorem lift_leaves (hd : Law D) (hu : Law U) (he : 0 ≤ e) (htree : Thin D e)
    (h : Leaves U e) (hf : Fits D U U) :
    ∃ (x : Y → X) (p : Y → ℝ), (∀ i, 0 ≤ p i) ∧
      ∀ a b, a ≠ b → D (x a) (x b) ≤ p a + p b + U a b ∧
        p a + p b + U a b ≤ D (x a) (x b) + 3*e := by
  obtain ⟨F,ht,hb,hl⟩ := hf
  choose k hk using h.1
  choose x hx using fun a => hl a (k a)
  have hs (a b : Y) (hab : a ≠ b) :=
    facing hu he htree h ht hb hl (hk a) (hx a) b hab
  exact ⟨x,fun a => F a (x a),fun i => nonnegative hd (ht i).1 _,fun a b hab =>
    ⟨cross_bound ht hb a b _ _,separate hu htree h ht hb hab (hs a b hab) (hs b a hab.symm)⟩⟩

theorem trim_iff [Fintype X] [Fintype Y] [Nonempty Y] (hd : Law D) (hu : Law U)
    (htree : TreeLaw D) (h : Leaves U 0) :
    Fits D U U ↔ ∃ (x : Y → X) (p : Y → ℝ), Function.Injective x ∧ (∀ a, 0 ≤ p a) ∧
      ∀ a b, a ≠ b → D (x a) (x b) = p a + p b + U a b := by
  constructor
  · intro hf
    have h0 : Thin D 0 := by simpa [Thin,TreeLaw] using htree
    obtain ⟨x,p,hp,hx⟩ := lift_leaves hd hu le_rfl h0 h hf
    have eq (a b : Y) (hab : a ≠ b) : D (x a) (x b) = p a + p b + U a b :=
      le_antisymm (hx a b hab).1 (by simpa using (hx a b hab).2)
    refine ⟨x,p,?_,hp,eq⟩
    intro a b he
    by_contra hn
    have H := eq a b hn
    rw [he,hd.diag] at H
    linarith [h.2 a b b hn hn,hu.diag b,hp a,hp b]
  · rintro ⟨x,p,_,hp,h⟩
    exact trim_sufficient hd hu x p hp h

end SpanScale
