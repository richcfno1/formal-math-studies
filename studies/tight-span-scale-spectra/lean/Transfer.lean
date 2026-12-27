import Lifting
import Pins

namespace SpanScale
variable {X Y Z : Type} {D : MatrixOn X} {B : MatrixOn Z} {L U : MatrixOn Y}

theorem canonical (hd : Law D) : Fits D D D := by
  refine ⟨D,fun a => ⟨?_,?_⟩,?_,?_⟩
  · intro b c
    rw [hd.symm a b]
    exact hd.tri b a c
  · intro b
    exact ⟨a,by rw [hd.diag,add_zero,hd.symm]⟩
  · intro a b c
    rw [add_comm]
    exact hd.tri a b c
  · intro a b
    exact ⟨a,by rw [hd.diag,zero_add,hd.symm]⟩

/-- Transfer all distance requirements in one direction. No enlargement of U. -/
theorem transfer [Fintype Z] [Fintype Y] [Nonempty Y]
    (hd : Law D) (hz : Law B) (hu : Law U) (f : X → Z) {u v : ℝ}
    (up : ∀ a b, B (f a) (f b) ≤ D a b + u)
    (down : ∀ a b, D a b ≤ B (f a) (f b) + v) (hf : Fits D L U) :
    Fits B (fun i j => L i j - (u+v)) U := by
  obtain ⟨x,p,hp,hq⟩ := pin_necessity hd hf
  apply (pin_test hz hu).mpr
  refine ⟨fun i => f (x i),fun i => p i + u/2,?_,?_⟩
  · intro i
    have h := hp i
    unfold offset at h ⊢
    linarith [down (x i) (x (mate i))]
  · intro i j
    have h := hq i j
    unfold need at h ⊢
    linarith [up (x i) (x j)]

theorem monotone {L' : MatrixOn Y} (hl : ∀ i j, L' i j ≤ L i j)
    (hf : Fits D L U) : Fits D L' U := by
  obtain ⟨F,ht,hb,h⟩ := hf
  refine ⟨F,ht,hb,fun a b => ?_⟩
  obtain ⟨x,hx⟩ := h a b
  exact ⟨x,by linarith [hl a b]⟩

theorem four_obstruction {e : ℝ} (h : Thin D e) (hf : Fits D L U) (a b c d : Y) :
    L a b + L c d ≤ max (U a c + U b d) (U a d + U b c) + e := by
  obtain ⟨F,ht,hb,hl⟩ := hf
  obtain ⟨x,y,hx⟩ := (directed (ht b)).mp (hl a b)
  obtain ⟨z,w,hz⟩ := (directed (ht d)).mp (hl c d)
  have H := h x y z w
  rw [← max_add_add_right] at H ⊢
  rcases le_max_iff.mp H with H|H
  · exact le_max_iff.mpr (.inl (by linarith [cross_bound ht hb a c x z, cross_bound ht hb b d y w]))
  · exact le_max_iff.mpr (.inr (by linarith [cross_bound ht hb a d x w, cross_bound ht hb b c y z]))

end SpanScale
