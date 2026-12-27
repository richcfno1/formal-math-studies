import Shape

/-! Marked erasures and arbitrary unmarked replacements. The reconstruction
is shape preserving even when the set of data-compatible functions is nonconvex. -/

namespace Recovery
open Finset
noncomputable section

variable {s d e b : Finset ℕ} {m n h k i j u v : ℕ}
variable {x δ y : ℕ → ℝ} {f g : ℝ → ℝ} {R t a z : ℝ}

def Fits (s : Finset ℕ) (x δ : ℕ → ℝ) (u v : ℕ)
    (e : Finset ℕ) (y : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  Shape f ∧ #e ≤ u ∧ ∃ b : Finset ℕ, #b ≤ v ∧
    ∀ i ∈ s, i ∉ e → i ∉ b → |y i - f (x i)| ≤ δ i

abbrev Rule := Finset ℕ → (ℕ → ℝ) → ℝ → ℝ

def Valid (s : Finset ℕ) (x δ : ℕ → ℝ) (u v : ℕ) (R : ℝ) (A : Rule) : Prop :=
  ∀ e y f, Fits s x δ u v e y f → Shape (A e y) ∧
    ∀ t, UnitI t → |A e y t - f t| ≤ R

def Recover (s : Finset ℕ) (x δ : ℕ → ℝ) (u v : ℕ) (R : ℝ) : Prop :=
  ∃ A, Valid s x δ u v R A

def Diameter (s : Finset ℕ) (x δ : ℕ → ℝ) (u v : ℕ) (R : ℝ) : Prop :=
  ∀ e y f g, Fits s x δ u v e y f → Fits s x δ u v e y g →
    ∀ t, UnitI t → f t - g t ≤ 2*R

def values (s : Finset ℕ) (x δ : ℕ → ℝ) (u v : ℕ)
    (e : Finset ℕ) (y : ℕ → ℝ) (t : ℝ) : Set ℝ :=
  {z | ∃ f, Fits s x δ u v e y f ∧ f t = z}

def center (s : Finset ℕ) (x δ : ℕ → ℝ) (u v : ℕ) (R : ℝ) : Rule :=
  fun e y t => sSup (values s x δ u v e y t) - R

theorem Recover.diameter (h : Recover s x δ u v R) : Diameter s x δ u v R := by
  obtain ⟨A,h⟩ := h
  intro e y f g hf hg t ht
  linarith [(abs_le.mp ((h e y f hf).2 t ht)).1,(abs_le.mp ((h e y g hg).2 t ht)).2]

theorem Diameter.bound (h : Diameter s x δ u v R) (hf : Fits s x δ u v e y f)
    (ht : UnitI t) : f t ≤ sSup (values s x δ u v e y t) ∧
      sSup (values s x δ u v e y t) ≤ f t+2*R := by
  have h1 : f t ∈ values s x δ u v e y t := ⟨f,hf,rfl⟩
  have h2 : f t+2*R ∈ upperBounds (values s x δ u v e y t) := by
    rintro a ⟨g,hg,rfl⟩
    linarith [h e y g f hg hf t ht]
  exact ⟨le_csSup ⟨_,h2⟩ h1,csSup_le ⟨_,h1⟩ h2⟩

theorem Diameter.center (h : Diameter s x δ u v R) :
    Valid s x δ u v R (Recovery.center s x δ u v R) := by
  intro e y f hf
  let F := fun t => sSup (values s x δ u v e y t)
  have ne (t : ℝ) : (values s x δ u v e y t).Nonempty := ⟨_,f,hf,rfl⟩
  constructor
  · constructor
    · intro l r hl hr
      have ht : F l ≤ F r + |l-r| := by
        apply csSup_le (ne _)
        rintro _ ⟨g,hg,rfl⟩
        exact (sub_le_iff_le_add.mp (hg.1.lip l r hl hr)).trans
          (by linarith [show g r ≤ F r from (h.bound hg hr).1])
      change (F l-R)-(F r-R) ≤ _
      linarith
    intro l t r hl ht hr hlt htr
    have hc : F t ≤ (F r*(t-l) + F l*(r-t))/(r-l) := by
      apply csSup_le (ne _)
      rintro _ ⟨g,hg,rfl⟩
      rw [le_div_iff₀ (sub_pos.mpr (hlt.trans htr))]
      linarith [hg.1.chord l t r hl ht hr hlt htr,
        mul_le_mul_of_nonneg_right (show g r ≤ F r from (h.bound hg hr).1) (sub_nonneg.mpr hlt.le),
        mul_le_mul_of_nonneg_right (show g l ≤ F l from (h.bound hg hl).1) (sub_nonneg.mpr htr.le)]
    rw [le_div_iff₀ (sub_pos.mpr (hlt.trans htr))] at hc
    change (F t-R-(F l-R))*(r-t) ≤ (F r-R-(F t-R))*(t-l)
    linarith
  intro t ht
  obtain ⟨h1,h2⟩ := h.bound hf ht
  rw [Recovery.center,abs_le]
  constructor <;> linarith

theorem recover_iff : Recover s x δ u v R ↔ Diameter s x δ u v R :=
  ⟨Recover.diameter, fun h => ⟨_,h.center⟩⟩

theorem split_two (h : #d ≤ u+v) : ∃ b : Finset ℕ, #b ≤ u ∧ #(d \ b) ≤ v := by
  obtain ⟨b,hb,hc⟩ := exists_subset_card_eq (show min u #d ≤ #d from min_le_right _ _)
  refine ⟨b,by omega,?_⟩
  rw [card_sdiff_of_subset hb]
  omega

theorem indistinguishable (hd : #d ≤ u+v+v) (hf : Shape f) (hg : Shape g)
    (he : Errors s δ) (h : ∀ i ∈ s \ d, |f (x i)-g (x i)| ≤ 2*δ i) :
    ∃ e y, Fits s x δ u v e y f ∧ Fits s x δ u v e y g := by
  obtain ⟨e,he',hd'⟩ := split_two (show #d ≤ u + (v+v) by omega)
  obtain ⟨b,hb,hb'⟩ := split_two hd'
  let y : ℕ → ℝ := fun i =>
    if i ∈ b then g (x i) else if i ∈ d then f (x i) else (f (x i)+g (x i))/2
  refine ⟨e,y,⟨hf,he',b,hb,?_⟩,hg,he',_,hb',?_⟩
  · intro i hi _ hib
    dsimp [y]
    rw [ite_eq_right hib]
    split
    · simpa using he i hi
    next hid =>
      have hh := abs_le.mp (h i (mem_sdiff.mpr ⟨hi,hid⟩))
      rw [abs_le]
      constructor <;> linarith
  intro i hi hie hib
  dsimp [y]
  split
  · simpa using he i hi
  next hbi =>
    have hid : i ∉ d := fun hdi => hib (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hdi,hie⟩,hbi⟩)
    rw [ite_eq_right hid,abs_le]
    have hh := abs_le.mp (h i (mem_sdiff.mpr ⟨hi,hid⟩))
    constructor <;> linarith

def Covered (s : Finset ℕ) (x δ : ℕ → ℝ) (R : ℝ) : Prop :=
  ∀ t, UnitI t → ∀ a, UnitI a → ∃ i ∈ s, risk (x i) (δ i) t a ≤ R

def Robust (s : Finset ℕ) (x δ : ℕ → ℝ) (k : ℕ) (R : ℝ) : Prop :=
  ∀ d : Finset ℕ, #d ≤ k → Covered (s \ d) x δ R

theorem Robust.diameter (hs : Sites s x) (h : Robust s x δ (u+v+v) R) :
    Diameter s x δ u v R := by
  rintro e y f g ⟨hf,he,b,hb,hf'⟩ ⟨hg,_,c,hc,hg'⟩ t ht
  obtain ⟨a,ha,ha',hsup⟩ := hf.support ht
  have hd : #(e ∪ b ∪ c) ≤ u+v+v :=
    (card_union_le _ _).trans (Nat.add_le_add ((card_union_le e b).trans
      (Nat.add_le_add he hb)) hc)
  obtain ⟨i,hi,hr⟩ := h _ hd t ht ((a+1)/2) ⟨by linarith,by linarith⟩
  simp only [mem_sdiff,mem_union,not_or] at hi
  obtain ⟨hi,⟨hie,hib⟩,hic⟩ := hi
  unfold risk at hr
  linarith [(abs_le.mp (hf' i hi hie hib)).1, (abs_le.mp (hg' i hi hie hic)).2,
    hsup _ (hs i hi),hg.lip _ _ (hs i hi) ht]

theorem margin (h : ∀ i ∈ s, R < y i) : ∃ r, R < r ∧ ∀ i ∈ s, r ≤ y i := by
  rcases s.eq_empty_or_nonempty with h'|h'
  · subst s
    exact ⟨R+1,by linarith,by simp⟩
  obtain ⟨i,hi,hm⟩ := exists_min_image s y h'
  exact ⟨y i,h i hi,hm⟩

theorem Diameter.robust (he : Errors s δ) (h : Diameter s x δ u v R) :
    Robust s x δ (u+v+v) R := by
  intro d hd t ht a ha
  by_contra! hbad
  obtain ⟨r,hr,hr'⟩ := margin (y:=fun i => risk (x i) (δ i) t a) hbad
  let f := raised t (2*r) (2*a-1)
  have hf : Shape f := shape_raised t _ (by linarith [ha.1]) (by linarith [ha.2])
  have hc : ∀ i ∈ s \ d, |f (x i)-cone t (x i)| ≤ 2*δ i := by
    intro i hi
    have hi' := he i (mem_sdiff.mp hi).1
    have hh := hr' i hi
    change risk (x i) (δ i) t a ≥ r at hh
    unfold risk at hh
    simp only [f,raised,cone]
    rw [abs_le]
    exact ⟨by linarith [le_max_left |x i-t| (2*r+(2*a-1)*(x i-t))],
      sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))⟩
  obtain ⟨e,y,h1,h2⟩ := indistinguishable hd hf (shape_cone t) he hc
  have hh := h e y _ _ h1 h2 t ht
  simp only [f,raised,cone,sub_self,abs_zero,mul_zero,add_zero,sub_zero] at hh
  linarith [le_max_right (0:ℝ) (2*r)]

theorem recovery (hs : Sites s x) (he : Errors s δ) :
    Recover s x δ u v R ↔ Robust s x δ (u+v+v) R :=
  recover_iff.trans ⟨Diameter.robust he, Robust.diameter hs⟩

theorem impossible (he : Errors s δ) (hm : #s ≤ u+v+v) :
    ¬ Recover s x δ u v R := by
  intro h
  obtain ⟨i,hi,_⟩ := h.diameter.robust he s hm 0 ⟨le_rfl,zero_le_one⟩ 0 ⟨le_rfl,zero_le_one⟩
  simp at hi

end
end Recovery
