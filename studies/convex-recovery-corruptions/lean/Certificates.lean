import Cuts

/-! Every partition test has a certificate on at most three active sites.
The certificate compares endpoints of two explicit open intervals. -/

namespace Recovery
open Finset
noncomputable section

variable {s d e b : Finset ℕ} {m n h k i j u v : ℕ}
variable {x δ y : ℕ → ℝ} {f g : ℝ → ℝ} {R t a z : ℝ}

variable {l r : Finset ℕ} {p q : ℕ × ℕ}

def root (D z u : ℝ) (sign : ℝ) := (z + sign*Real.sqrt (z^2-4*D*u))/(2*D)

def lo (x δ : ℕ → ℝ) (R : ℝ) (p : ℕ × ℕ) :=
  let D := x p.2 - x p.1
  max 0 (root D (D+δ p.2-δ p.1) (R-δ p.1) (-1))

def hi (x δ : ℕ → ℝ) (R : ℝ) (p : ℕ × ℕ) :=
  let D := x p.2 - x p.1
  min 1 (root D (D+δ p.2-δ p.1) (R-δ p.1) 1)

theorem quadratic {D z u : ℝ} (hd : 0 < D) :
    root D z u (-1) < a ∧ a < root D z u 1 ↔ 0 < z*a-D*a^2-u := by
  rw [root,root, div_lt_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  have h := Real.lt_sqrt (y:=z^2-4*D*u) (abs_nonneg (2*D*a-z))
  rw [abs_lt,sq_abs] at h
  calc
    _ ↔ -(Real.sqrt (z^2-4*D*u)) < 2*D*a-z ∧ 2*D*a-z < Real.sqrt (z^2-4*D*u) := by
      constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
    _ ↔ (2*D*a-z)^2 < z^2-4*D*u := h
    _ ↔ 0 < z*a-D*a^2-u := by
      conv_rhs => rw [← mul_lt_mul_iff_right₀ (show 0 < 4*D by positivity)]
      constructor <;> intro h1 <;> linarith

theorem Split.positive (h : Split s x δ R l r) (hp : p ∈ l ×ˢ r) :
    lo x δ R p < a ∧ a < hi x δ R p ↔ UnitI a ∧ 0 < gap x δ R p a := by
  obtain ⟨hl,hr⟩ := mem_product.mp hp
  have hd := sub_pos.mpr (h.order _ hl _ hr)
  simp only [lo,hi,max_lt_iff,lt_min_iff]
  have hp' := (h.low hl).2
  have hq' := (h.high hr).2
  constructor
  · rintro ⟨⟨ha,h1⟩,ha',h2⟩
    refine ⟨⟨ha.le,ha'.le⟩,?_⟩
    unfold gap
    linarith [(quadratic hd).mp ⟨h1,h2⟩]
  rintro ⟨⟨ha,ha'⟩,hm⟩
  unfold gap at hm
  have ha0 : 0 < a := ha.lt_of_ne fun e => by rw [← e] at hm; linarith
  have ha1 : a < 1 := ha'.lt_of_ne fun e => by rw [e] at hm; linarith
  have hh := (quadratic (a:=a) (z:=x p.2-x p.1+δ p.2-δ p.1) (u:=R-δ p.1) hd).mpr
    (by linarith)
  exact ⟨⟨ha0,hh.1⟩,ha1,hh.2⟩

def Local (x δ : ℕ → ℝ) (R : ℝ) (l r : Finset ℕ) : Prop :=
  ∃ p ∈ l ×ˢ r, ∃ q ∈ l ×ˢ r, (p.1 = q.1 ∨ p.2 = q.2) ∧ hi x δ R p ≤ lo x δ R q

theorem Local.cross (h : Split s x δ R l r) (hc : Local x δ R l r) :
    Cross x δ R l r := by
  obtain ⟨p,hp,q,hq,_,hm⟩ := hc
  intro a ha
  by_contra! hb
  exact (h.positive hp |>.mpr ⟨ha,hb p hp⟩).2.not_ge
    (hm.trans ((h.positive hq).mpr ⟨ha,hb q hq⟩).1.le)

theorem shorten (h : Split s x δ R l r) (hp : p ∈ l ×ˢ r) (hq : q ∈ l ×ˢ r)
    (hm : hi x δ R p ≤ lo x δ R q) : Local x δ R l r := by
  by_contra hb
  have h' (b c : ℕ × ℕ) (h1 : b ∈ l ×ˢ r) (h2 : c ∈ l ×ˢ r)
      (h3 : b.1 = c.1 ∨ b.2 = c.2) : lo x δ R c < hi x δ R b :=
    lt_of_not_ge fun hd => hb ⟨b,h1,c,h2,h3,hd⟩
  let t := hi x δ R p
  have ht : UnitI t := ⟨(le_max_left _ _).trans (h' p p hp hp (Or.inl rfl)).le,min_le_left _ _⟩
  have h1 : gap x δ R p t ≤ 0 :=
    le_of_not_gt fun hz => (lt_irrefl t) ((h.positive hp).mpr ⟨ht,hz⟩).2
  have h2 : gap x δ R q t ≤ 0 :=
    le_of_not_gt fun hz => hm.not_gt ((h.positive hq).mpr ⟨ht,hz⟩).1
  have aux (b : ℕ × ℕ) (hb' : b ∈ l ×ˢ r) (h3 : p.1 = b.1 ∨ p.2 = b.2)
      (h4 : b.1 = q.1 ∨ b.2 = q.2) : 0 < gap x δ R b t :=
    ((h.positive hb').mp ⟨h' _ _ hp hb' h3, hm.trans_lt (h' _ _ hb' hq h4)⟩).2
  obtain ⟨hp1,hp2⟩ := mem_product.mp hp
  obtain ⟨hq1,hq2⟩ := mem_product.mp hq
  have h3 := aux (p.1,q.2) (mem_product.mpr ⟨hp1,hq2⟩) (Or.inl rfl) (Or.inr rfl)
  have h4 := aux (q.1,p.2) (mem_product.mpr ⟨hq1,hp2⟩) (Or.inr rfl) (Or.inl rfl)
  simp only [gap] at h1 h2 h3 h4
  linarith

theorem cross_iff (h : Split s x δ R l r) :
    Cross x δ R l r ↔ Local x δ R l r := by
  refine ⟨fun hc => ?_, Local.cross h⟩
  have hn : (l ×ˢ r).Nonempty := h.left.product h.right
  obtain ⟨p,hp,hp'⟩ := exists_min_image _ (hi x δ R) hn
  obtain ⟨q,hq,hq'⟩ := exists_max_image _ (lo x δ R) hn
  apply shorten h hp hq
  by_contra! hm
  let t := (lo x δ R q + hi x δ R p)/2
  have h1 : lo x δ R q < t := by dsimp [t]; linarith
  have h2 : t < hi x δ R p := by dsimp [t]; linarith
  obtain ⟨b,hb,hw⟩ := hc t ⟨(le_max_left _ _).trans h1.le,h2.le.trans (min_le_left _ _)⟩
  exact hw.not_gt ((h.positive hb).mp ⟨(hq' b hb).trans_lt h1,h2.trans_le (hp' b hb)⟩).2

def Test (s : Finset ℕ) (x δ : ℕ → ℝ) (R : ℝ) : Prop :=
  Boundary s x δ R ∧ ∀ l r, Split s x δ R l r → Local x δ R l r

theorem finite_test (hs : Sites s x) (he : Errors s δ) :
    Recover s x δ u v R ↔ ∀ d : Finset ℕ, #d ≤ u+v+v → Test (s \ d) x δ R := by
  rw [recovery hs he]
  unfold Robust Test
  apply forall_congr'
  intro d
  apply forall_congr'
  intro _
  rw [covered_iff (show Sites (s \ d) x from fun i hi => hs i (mem_sdiff.mp hi).1)]
  exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hp => cross_iff hp

end
end Recovery
