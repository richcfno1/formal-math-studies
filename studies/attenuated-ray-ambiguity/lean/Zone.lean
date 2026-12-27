import Calibration

namespace RayMask

def grow (d : Channel) (S : Mask) := S ∪ S.image (next d)
def spread : List Channel → Mask → Mask
  | [],S => S
  | d::l,S => grow d (spread l S)

def zone (S : Mask) (l : List Channel) := spread l (core S l)
def Positive (l : List Channel) := ∀ d ∈ l, 0 < d.2

def Alternates (S : Mask) (F : Grid) := ∀ n y,
  0 ≤ (-1:ℚ)^n * F n y ∧ (0 < (-1:ℚ)^n * F n y ↔ (n,y) ∈ S)

def stripe (S : Mask) (n : ℕ) (y : ℤ) : ℚ := if (n,y) ∈ S then (-1:ℚ)^n else 0

variable {S : Mask} {d : Channel} {F : Grid} {l : List Channel}

theorem grow_zero (y : ℤ) : (0,y) ∈ grow d S ↔ (0,y) ∈ S := by
  simp [grow,next]

theorem grow_succ (n : ℕ) (y : ℤ) :
    (n+1,y) ∈ grow d S ↔ (n+1,y) ∈ S ∨ (n,y-d.1) ∈ S := by
  rw [grow,Finset.mem_union]
  apply or_congr Iff.rfl
  constructor
  · intro h
    obtain ⟨⟨i,z⟩,hz,he⟩ := Finset.mem_image.mp h
    simp [next] at he
    simpa [he.1.symm,← he.2] using hz
  · intro h
    exact Finset.mem_image.mpr ⟨_,h,by simp [next]⟩

theorem spread_on (h : On S F) (l : List Channel) : On (spread l S) (weave l F) := by
  induction l with
  | nil => exact h
  | cons d l ih =>
    apply diff_on
    intro n y hy
    have hx := ih n y hy
    exact (mem_cut _).mpr ⟨Finset.mem_union_left _ hx,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)⟩

theorem ghost_on (h : F ∈ ghosts S l) : On (zone S l) F := by
  obtain ⟨x,rfl⟩ := h
  rw [synth_eq]
  exact spread_on (embedded x) l

theorem stripe_sign (S : Mask) : Alternates S (stripe S) := by
  intro n y
  by_cases h : (n,y) ∈ S
  · simp [stripe,h,← mul_pow]
  · simp [stripe,h]

theorem sign_on (h : Alternates S F) : On S F := by
  intro n y hn
  exact (h n y).2.mp (lt_of_le_of_ne (h n y).1
    (Ne.symm (mul_ne_zero (pow_ne_zero _ (by decide)) hn)))

theorem sign_step (hd : 0 < d.2) (h : Alternates S F) : Alternates (grow d S) (diff d F) := by
  intro n y
  cases n with
  | zero =>
    rw [grow_zero]
    exact h 0 y
  | succ n =>
    have he : (-1:ℚ)^(n+1) * diff d F (n+1) y =
        (-1:ℚ)^(n+1) * F (n+1) y + d.2*((-1:ℚ)^n * F n (y-d.1)) := by
      rw [diff,pow_succ]
      ring
    rw [he,grow_succ,← (h _ _).2,← (h _ _).2]
    have ha := (h (n+1) y).1
    have hb := (h n (y-d.1)).1
    have hc := mul_nonneg hd.le hb
    refine ⟨add_nonneg ha hc,?_,?_⟩
    · intro ht
      by_contra! hh
      rw [le_antisymm hh.1 ha,le_antisymm hh.2 hb,mul_zero,add_zero] at ht
      exact lt_irrefl _ ht
    · rintro (hx|hx)
      · exact add_pos_of_pos_of_nonneg hx hc
      · exact add_pos_of_nonneg_of_pos ha (mul_pos hd hx)

theorem sign_product (hl : Positive l) (h : Alternates S F) :
    Alternates (spread l S) (weave l F) := by
  induction l with
  | nil => exact h
  | cons d l ih =>
    exact sign_step (hl d List.mem_cons_self) (ih (fun e he => hl e (List.mem_cons_of_mem _ he)))

theorem simultaneous (S : Mask) (hl : Positive l) :
    ∃ F ∈ ghosts S l, ∀ n y, F n y ≠ 0 ↔ (n,y) ∈ zone S l := by
  let A := core S l
  have hx := sign_product hl (stripe_sign A)
  have ht := coordinates (sign_on (stripe_sign A))
  refine ⟨weave l (stripe A),⟨(fun a => pixel a (stripe A)),?_⟩,?_⟩
  · rw [synth_eq,ht]
  · intro n y
    refine ⟨fun he => sign_on hx n y he,?_⟩
    intro hy he
    have := (hx n y).2.mpr hy
    simp [he] at this

end RayMask
