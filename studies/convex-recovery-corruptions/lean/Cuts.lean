import Ambiguity

/-! A directional cover is equivalent to endpoint constraints and
overlap across each ordered partition of the active sites. -/

namespace Recovery
open Finset
noncomputable section

variable {s d e b : Finset ℕ} {m n h k i j u v : ℕ}
variable {x δ y : ℕ → ℝ} {f g : ℝ → ℝ} {R t a z : ℝ}

variable {l r : Finset ℕ} {p q : ℕ × ℕ}

def active (s : Finset ℕ) (δ : ℕ → ℝ) (R : ℝ) :=
  s.filter (fun i => δ i ≤ R)

structure Split (s : Finset ℕ) (x δ : ℕ → ℝ) (R : ℝ) (l r : Finset ℕ) : Prop where
  left : l.Nonempty
  right : r.Nonempty
  union : l ∪ r = active s δ R
  order : ∀ i ∈ l, ∀ j ∈ r, x i < x j

def Boundary (s : Finset ℕ) (x δ : ℕ → ℝ) (R : ℝ) : Prop :=
  (∃ i ∈ s, δ i + x i ≤ R) ∧ ∃ i ∈ s, δ i + (1-x i) ≤ R

def gap (x δ : ℕ → ℝ) (R : ℝ) (p : ℕ × ℕ) (a : ℝ) :=
  (x p.2-x p.1)*a*(1-a)-(R-δ p.1)*(1-a)-(R-δ p.2)*a

def Cross (x δ : ℕ → ℝ) (R : ℝ) (l r : Finset ℕ) : Prop :=
  ∀ a, UnitI a → ∃ p ∈ l ×ˢ r, gap x δ R p a ≤ 0

theorem Split.low (h : Split s x δ R l r) (hi : i ∈ l) : i ∈ s ∧ δ i ≤ R :=
  mem_filter.mp (show i ∈ active s δ R by rw [← h.union]; exact mem_union_left _ hi)

theorem Split.high (h : Split s x δ R l r) (hi : i ∈ r) : i ∈ s ∧ δ i ≤ R :=
  mem_filter.mp (show i ∈ active s δ R by rw [← h.union]; exact mem_union_right _ hi)

theorem Covered.boundary (hs : Sites s x) (h : Covered s x δ R) : Boundary s x δ R := by
  have h0 : UnitI 0 := ⟨le_rfl,zero_le_one⟩
  have h1 : UnitI 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨i,hi,hx⟩ := h 0 h0 0 h0
  obtain ⟨j,hj,hy⟩ := h 1 h1 1 h1
  rw [risk_right (hs i hi).1] at hx
  rw [risk_left (hs j hj).2] at hy
  exact ⟨⟨i,hi,by linarith⟩,j,hj,by linarith⟩

theorem uncovered_gap (ha : UnitI a)
    (hi : R < δ i + a*(t-x i)) (hj : R < δ j + (1-a)*(x j-t))
    (hi' : δ i ≤ R) : 0 < gap x δ R (i,j) a := by
  have ha' : 0 < a := ha.1.lt_of_ne fun h => by rw [← h] at hi; linarith
  unfold gap
  dsimp
  linarith [mul_lt_mul_of_pos_right hj ha',
    mul_le_mul_of_nonneg_right hi.le (sub_nonneg.mpr ha.2)]

theorem Covered.cross (hs : Sites s x) (h : Covered s x δ R)
    (hp : Split s x δ R l r) : Cross x δ R l r := by
  intro a ha
  by_contra! hbad
  obtain ⟨i,hi⟩ := hp.left
  obtain ⟨j,hj⟩ := hp.right
  have hpos := hbad (i,j) (mem_product.mpr ⟨hi,hj⟩)
  simp only [gap] at hpos
  have ha0 : 0 < a := ha.1.lt_of_ne fun he => by rw [← he] at hpos; linarith [(hp.low hi).2]
  have ha1 : a < 1 := ha.2.lt_of_ne fun he => by rw [he] at hpos; linarith [(hp.high hj).2]
  let L := fun i => x i + (R-δ i)/a
  let U := fun j => x j - (R-δ j)/(1-a)
  obtain ⟨b,hb,hL⟩ := exists_max_image l L hp.left
  obtain ⟨c,hc,hU⟩ := exists_min_image r U hp.right
  have hl : x b ≤ L b := le_add_of_nonneg_right
    (div_nonneg (sub_nonneg.mpr (hp.low hb).2) ha0.le)
  have hu : U c ≤ x c := sub_le_self _ (div_nonneg
    (sub_nonneg.mpr (hp.high hc).2) (sub_nonneg.mpr ha1.le))
  have hd : L b < U c := by
    have hm := hbad (b,c) (mem_product.mpr ⟨hb,hc⟩)
    simp only [gap] at hm
    dsimp [L,U]
    have h1 := sub_pos.mpr ha1
    field_simp
    linarith
  let t := (L b + U c)/2
  have hlt : L b < t := by dsimp [t]; linarith
  have hgt : t < U c := by dsimp [t]; linarith
  have ht : UnitI t :=
    ⟨((hs b (hp.low hb).1).1.trans hl).trans hlt.le,
      hgt.le.trans (hu.trans (hs c (hp.high hc).1).2)⟩
  obtain ⟨z,hz,hw⟩ := h t ht a ha
  have hza : z ∈ active s δ R := mem_filter.mpr ⟨hz,(risk_nonneg ha).trans hw⟩
  rw [← hp.union] at hza
  rcases mem_union.mp hza with hzl|hzr
  · have hzt := (hL z hzl).trans_lt hlt
    have hz' : x z < t := lt_of_le_of_lt
      (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (hp.low hzl).2) ha0.le)) hzt
    rw [risk_left hz'.le] at hw
    dsimp [L] at hzt
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ ha0] at hzt
    linarith
  have hzt := hgt.trans_le (hU z hzr)
  have hz' : t < x z := lt_of_lt_of_le hzt (sub_le_self _
    (div_nonneg (sub_nonneg.mpr (hp.high hzr).2) (sub_nonneg.mpr ha1.le)))
  rw [risk_right hz'.le] at hw
  dsimp [U] at hzt
  rw [lt_sub_comm,div_lt_iff₀ (sub_pos.mpr ha1)] at hzt
  linarith

theorem covered_iff (hs : Sites s x) :
    Covered s x δ R ↔ Boundary s x δ R ∧
      ∀ l r, Split s x δ R l r → Cross x δ R l r := by
  refine ⟨fun h => ⟨h.boundary hs,fun _ _ => h.cross hs⟩,?_⟩
  rintro ⟨⟨⟨i,hi,hi'⟩,j,hj,hj'⟩,hc⟩ t ht a ha
  by_contra! hbad
  have hil : x i ≤ t := by
    by_contra! hi''
    have hm := hbad i hi
    rw [risk_right hi''.le] at hm
    nlinarith [ht.1,ha.1]
  have hjr : t < x j := by
    by_contra! hj''
    have hm := hbad j hj
    rw [risk_left hj''] at hm
    nlinarith [ht.2,ha.2]
  let l := (active s δ R).filter (fun k => x k ≤ t)
  let r := (active s δ R).filter (fun k => t < x k)
  have hp : Split s x δ R l r := by
    constructor
    · exact ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨hi,by linarith [(hs i hi).1]⟩,hil⟩⟩
    · exact ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨hj,by linarith [(hs j hj).2]⟩,hjr⟩⟩
    · ext k
      simp only [l,r,mem_union,mem_filter]
      grind
    intro b hb c hc'
    exact lt_of_le_of_lt (mem_filter.mp hb).2 (mem_filter.mp hc').2
  obtain ⟨⟨b,c⟩,hbc,hw⟩ := hc l r hp a ha
  obtain ⟨hb,hc'⟩ := mem_product.mp hbc
  change b ∈ l at hb
  change c ∈ r at hc'
  have h1 := hbad b (hp.low hb).1
  have h2 := hbad c (hp.high hc').1
  rw [risk_left (mem_filter.mp hb).2] at h1
  rw [risk_right (mem_filter.mp hc').2.le] at h2
  exact hw.not_gt (uncovered_gap ha h1 h2 (hp.low hb).2)

end
end Recovery
