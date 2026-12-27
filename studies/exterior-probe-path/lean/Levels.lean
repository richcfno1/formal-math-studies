import Path

/-! A rank bound on the number of distinct strict winners. -/
noncomputable section
open Polynomial Lagrange Finset
namespace Exterior

variable {d : ℕ} {x y : Fin d → ℝ} {z A B : ℝ} {h : ℝ → ℝ} {D : Finset ℝ}

def rankOf (D : Finset ℝ) (a : ℝ) := (D.filter fun t => t < a).card

def level (D : Finset ℝ) (x : Fin d → ℝ) : ℕ := ∑ i, (rankOf D (x i) - i.val)

def Solo (D : Finset ℝ) (h : ℝ → ℝ) (A z : ℝ) (x : Fin d → ℝ) :=
  Optimal D h A z x ∧ ∀ y, Optimal D h A z y → y = x

theorem rank_strict {a b : ℝ} (ha : a ∈ D) (hab : a < b) :
    rankOf D a < rankOf D b := by
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).mpr ⟨a,mem_filter.mpr ⟨ha,hab⟩,by simp⟩
  intro c hc
  exact mem_filter.mpr ⟨(mem_filter.mp hc).1,(mem_filter.mp hc).2.trans hab⟩

theorem rank_order {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) :
    rankOf D a ≤ rankOf D b ↔ a ≤ b := by
  constructor
  · exact fun h => le_of_not_gt fun h' => (rank_strict hb h').not_ge h
  intro h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  exact (rank_strict ha h).le

theorem rank_bounds (hx : Design D x) (i : Fin d) :
    i.val ≤ rankOf D (x i) ∧ rankOf D (x i) ≤ i.val + (D.card - d) := by
  have hl : (Iio i).image x ⊆ D.filter (fun t => t < x i) :=
    image_subset_iff.mpr fun j hj => mem_filter.mpr ⟨hx.2 j,hx.1 (mem_Iio.mp hj)⟩
  have hr : (Ici i).image x ⊆ D.filter (fun t => ¬t < x i) :=
    image_subset_iff.mpr fun j hj => mem_filter.mpr
      ⟨hx.2 j,(hx.1.monotone (mem_Ici.mp hj)).not_gt⟩
  have h₁ := card_le_card hl
  have h₂ := card_le_card hr
  rw [card_image_of_injective _ hx.1.injective,Fin.card_Iio] at h₁
  rw [card_image_of_injective _ hx.1.injective,Fin.card_Ici] at h₂
  have ht := card_filter_add_card_filter_not (s := D) (fun t => t < x i)
  unfold rankOf
  omega

theorem rank_offsets (hx : Design D x) :
    Monotone (fun i => rankOf D (x i) - i.val) := by
  cases d with
  | zero => intro i; exact Fin.elim0 i
  | succ d =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have h := rank_strict (hx.2 i.castSucc) (hx.1 Fin.castSucc_lt_succ)
    simp only [Fin.val_succ,Fin.val_castSucc]
    omega

theorem level_cap (hx : Design D x) :
    level D x ≤ d * (D.card - d) := by
  have h := sum_le_card_nsmul univ (fun i => rankOf D (x i) - i.val)
    (D.card - d) (fun i _ => by have h := rank_bounds hx i; omega)
  simpa [level] using h

theorem level_full (hx : Design D x) (hv : level D x = d * (D.card - d)) (i : Fin d) :
    rankOf D (x i) = i.val + (D.card - d) := by
  have h (j : Fin d) (_ : j ∈ univ) : rankOf D (x j) - j.val ≤ D.card - d := by
    have hj := rank_bounds hx j
    omega
  have he : (∑ j, (rankOf D (x j) - j.val)) = ∑ _j : Fin d, (D.card - d) := by
    simpa [level] using hv
  have he' := (sum_eq_sum_iff_of_le h).mp he i (mem_univ _)
  have hi := rank_bounds hx i
  omega

theorem level_strict (hx : Design D x) (hy : Design D y) (ho : ∀ i, x i ≤ y i)
    (hne : x ≠ y) : level D x < level D y := by
  apply sum_lt_sum
  · intro i _
    exact Nat.sub_le_sub_right ((rank_order (hx.2 i) (hy.2 i)).mpr (ho i)) _
  have h : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i,hi⟩ := h
  have ht := rank_strict (hx.2 i) ((ho i).lt_of_ne hi)
  have he := rank_bounds hx i
  exact ⟨i,mem_univ _,by omega⟩

theorem count_cap (hz : ExteriorTo D z) (hh : ∀ a ∈ D, 0 ≤ h a)
    (S : Finset (Fin d → ℝ)) (hs : ∀ x ∈ S, ∃ A, 0 ≤ A ∧ Solo D h A z x) :
    S.card ≤ d * (D.card - d) + 1 := by
  have hi : Set.InjOn (level D (d:=d)) (↑S) := by
    intro x hx y hy he
    obtain ⟨a,ha,hx⟩ := hs x hx
    obtain ⟨b,hb,hy⟩ := hs y hy
    by_contra hne
    rcases lt_trichotomy a b with h | rfl | h
    · exact (level_strict hx.1.1 hy.1.1 (design_path hx.1 hy.1 hz hh ha h) hne).ne he
    · exact hne (hy.2 x hx.1)
    · exact (level_strict hy.1.1 hx.1.1 (design_path hy.1 hx.1 hz hh hb h) (Ne.symm hne)).ne he.symm
  have him : S.image (level D) ⊆ range (d * (D.card - d) + 1) := by
    refine image_subset_iff.mpr fun x hx => ?_
    obtain ⟨_,_,h₁⟩ := hs x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (level_cap h₁.1.1))
  simpa [card_image_of_injOn hi] using card_le_card him

theorem top_design (hd : d ≤ D.card) :
    ∃ x : Fin d → ℝ, Design D x ∧ level D x = d * (D.card - d) := by
  let e := D.orderEmbOfFin (rfl : D.card = D.card)
  have he (i : Fin D.card) : rankOf D (e i) = i.val := by
    have him : D.filter (fun t => t < e i) = (Iio i).image e := by
      ext a
      rw [mem_filter,mem_image]
      constructor
      · rintro ⟨ha,ha'⟩
        have hmem : a ∈ univ.image e := by rwa [show univ.image e = D from image_orderEmbOfFin_univ D rfl]
        obtain ⟨j,_,rfl⟩ := mem_image.mp hmem
        exact ⟨j,mem_Iio.mpr (e.lt_iff_lt.mp ha'),rfl⟩
      · rintro ⟨j,hj,rfl⟩
        exact ⟨orderEmbOfFin_mem D rfl j,e.strictMono (mem_Iio.mp hj)⟩
    rw [rankOf,him,card_image_of_injective _ e.injective,Fin.card_Iio]
  let u (i : Fin d) : Fin D.card := ⟨i.val + (D.card - d),by omega⟩
  have h₀ : StrictMono u := fun i j h => Nat.add_lt_add_right h _
  refine ⟨fun i => e (u i),⟨e.strictMono.comp h₀,fun i => orderEmbOfFin_mem D rfl (u i)⟩,?_⟩
  simp [level,he,u]

end Exterior
