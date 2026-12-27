import Spectrum
import Lifting

namespace SpanScale
open Finset
open scoped Classical

variable {X Y : Type} {D : MatrixOn X} {d : MatrixOn Y}

def Star (d : MatrixOn Y) :=
  ∃ w : Y → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ i j, i ≠ j → d i j = w i + w j

def Tagged (D : MatrixOn X) (d : MatrixOn Y) (x : Y → X) (s : ℝ) :=
  ∃ p : Y → ℝ, (∀ a, 0 ≤ p a) ∧
    ∀ a b, a ≠ b → D (x a) (x b) = p a + p b + s * d a b

def Three (Y : Type) := ∀ a : Y, ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem leaves_scaled (hl : Leaves d 0) {s : ℝ} (hs : 0 < s) :
    Leaves (scaled d s) 0 := by
  refine ⟨hl.1,fun a b c h k => ?_⟩
  have h1 := hl.2 a b c h k
  simp only [mul_zero,add_zero] at h1
  simpa only [scaled,mul_zero,add_zero,mul_add] using mul_lt_mul_of_pos_left h1 hs

theorem two_sizes (hy : Law d) (h3 : Three Y) {x : Y → X} {s t : ℝ}
    (hs : Tagged D d x s) (ht : Tagged D d x t) (hne : t ≠ s) : Star d := by
  obtain ⟨p,_,hp⟩ := hs
  obtain ⟨q,_,hq⟩ := ht
  let w (i : Y) := (p i - q i) / (t-s)
  have he (a b : Y) (h : a ≠ b) : d a b = w a + w b := by
    unfold w
    rw [← add_div,eq_div_iff (sub_ne_zero.mpr hne),mul_sub,mul_comm _ t,mul_comm _ s]
    linarith [hp a b h,hq a b h]
  refine ⟨w,fun a => ?_,he⟩
  obtain ⟨b,c,hb,hc,hbc⟩ := h3 a
  linarith [hy.tri b a c,he b a hb.symm,he a c hc,he b c hbc]

variable [Fintype X] [Fintype Y] [Nonempty Y]

theorem tags_iff (hd : Law D) (ht : TreeLaw D) (hy : Law d) (hl : Leaves d 0)
    {s : ℝ} (hs : 0 < s) : Embeds D d s ↔ ∃ x, Tagged D d x s := by
  constructor
  · intro hf
    obtain ⟨x,p,_,hp,h⟩ := (trim_iff hd (scale_law hy hs.le) ht (leaves_scaled hl hs)).mp hf
    exact ⟨x,p,hp,h⟩
  · rintro ⟨x,p,hp,h⟩
    exact trim_sufficient hd (scale_law hy hs.le) x p hp h

theorem finite_nonstar (hd : Law D) (ht : TreeLaw D) (hy : Law d) (hl : Leaves d 0)
    (h3 : Three Y) (hn : ¬Star d) :
    ∃ S : Finset ℝ, S.card ≤ Fintype.card (Y → X) ∧
      ∀ s, s ∈ S ↔ 0 < s ∧ Embeds D d s := by
  let A := (univ : Finset (Y → X)).filter fun x => ∃ t : ℝ, 0 < t ∧ Tagged D d x t
  have hex (x : Y → X) : ∃ s, x ∈ A → 0 < s ∧ Tagged D d x s := by
    by_cases h : x ∈ A
    · obtain ⟨s,hs⟩ := (mem_filter.mp h).2
      exact ⟨s,fun _ => hs⟩
    exact ⟨0,fun ha => (h ha).elim⟩
  choose f hf using hex
  refine ⟨A.image f,card_image_le.trans (card_le_univ _),fun s => ?_⟩
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hp,hs⟩ := hf x hx
    exact ⟨hp,(tags_iff hd ht hy hl hp).mpr ⟨x,hs⟩⟩
  · rintro ⟨hs,he⟩
    obtain ⟨x,hx⟩ := (tags_iff hd ht hy hl hs).mp he
    have ha : x ∈ A := mem_filter.mpr ⟨mem_univ _,s,hs,hx⟩
    exact mem_image.mpr ⟨x,ha,Classical.byContradiction fun h => hn (two_sizes hy h3 hx (hf x ha).2 h)⟩

theorem shrink_star (hd : Law D) (ht : TreeLaw D) (hy : Law d) (hl : Leaves d 0)
    (hw : Star d) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hf : Embeds D d t) : Embeds D d s := by
  obtain ⟨x,p,hp,hx⟩ := (tags_iff hd ht hy hl (hs.trans_le hst)).mp hf
  obtain ⟨w,hw,he⟩ := hw
  apply (tags_iff hd ht hy hl hs).mpr
  refine ⟨x,fun a => p a + (t-s)*w a,fun a =>
    add_nonneg (hp a) (mul_nonneg (sub_nonneg.mpr hst) (hw a)),fun a b hab => ?_⟩
  simp only [hx a b hab,he a b hab,mul_add,sub_mul]
  linarith

theorem interval_star [Nonempty X] (hd : Law D) (ht : TreeLaw D)
    (hy : Law d) (hl : Leaves d 0) (hw : Star d) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ s, 0 ≤ s → (Embeds D d s ↔ s ≤ R) := by
  obtain ⟨a⟩ := ‹Nonempty Y›
  obtain ⟨b,hb⟩ := hl.1 a
  have hp : 0 < d a b := by linarith [hl.2 a b b hb hb,hy.diag b]
  obtain ⟨R,hr,hf,hm⟩ := best_scale hd hy hp
  refine ⟨R,hr,fun s hs => ⟨hm s,fun h => ?_⟩⟩
  rcases hs.eq_or_lt with he|he
  · subst s
    exact zero_scale hd d
  exact shrink_star hd ht hy hl hw he h hf

end SpanScale
