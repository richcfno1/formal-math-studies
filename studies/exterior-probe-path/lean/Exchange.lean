import Contact

/-! Same-rank exchanges and simultaneous optimality at every exterior point. -/
noncomputable section
open Polynomial Lagrange Finset
namespace Exterior

variable {d : ℕ} {x y : Fin d → ℝ} {z A B : ℝ} {h : ℝ → ℝ} {D : Finset ℝ}

theorem overlap (hx : Design D x) (hz : ExteriorTo D z) : ∀ i, x i < z :=
  fun i => hz _ (hx.2 i)

theorem radius_nn (hh : ∀ a ∈ D, 0 ≤ h a) (ha : 0 ≤ A) (hx : Design D x) (hz : ∀ i, x i < z) :
    0 ≤ radius h A x z :=
  add_nonneg (mul_nonneg ha (factor_pos hz).le)
    (sum_nonneg fun i _ => mul_nonneg (hh _ (hx.2 i)) (abs_nonneg _))

theorem amplify (hx : StrictMono x) (hz : ∀ i, x i < z) (i : Fin d) :
    0 < |weight x i z| := by
  rw [← signed_weight hx hz]
  exact weight_sign hx hz i

def slack (h : ℝ → ℝ) (A : ℝ) (x : Fin d → ℝ) (i : Fin d) (a : ℝ) :=
  h a - signs i * eval a (contact h A x)

theorem slack_self (h : ℝ → ℝ) (A : ℝ) (hx : StrictMono x) (i : Fin d) :
    slack h A x i (x i) = 0 := by
  rw [slack,contact_node h A hx,← mul_assoc,signs_sq,one_mul,sub_self]

theorem gap (h : ℝ → ℝ) (A : ℝ) (hx : Design D x) (hy : Design D y) (hz : ExteriorTo D z) :
    radius h A y z - radius h A x z = ∑ i, slack h A x i (y i) * |weight y i z| := by
  rw [← contact_radius h A hx.1 (overlap hx hz),contact_at h A hx.1 hy.1 z,radius,predict,
    add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [slack,sub_mul,← signed_weight hy.1 (overlap hy hz)]
  have hh := signs_sq i
  linear_combination eval (y i) (contact h A x) * weight y i z * hh

theorem rank_update (hx : Design D x) {a : ℝ} (ha : a ∈ D) (i : Fin d)
    (hl : ∀ j, j < i → x j < a) (hr : ∀ j, i < j → a < x j) :
    Design D (Function.update x i a) := by
  constructor
  · intro j k hjk
    by_cases hj : j = i
    · subst j
      rw [Function.update_self,Function.update_of_ne hjk.ne']
      exact hr _ hjk
    by_cases hk : k = i
    · subst k
      rw [Function.update_self,Function.update_of_ne hj]
      exact hl _ hjk
    rw [Function.update_of_ne hj,Function.update_of_ne hk]
    exact hx.1 hjk
  · intro j
    by_cases hj : j = i
    · subst j
      rwa [Function.update_self]
    rw [Function.update_of_ne hj]
    exact hx.2 j

theorem exchange (ho : Optimal D h A z x) (hz : ExteriorTo D z) {a : ℝ} (ha : a ∈ D)
    (i : Fin d) (hl : ∀ j, j < i → x j < a) (hr : ∀ j, i < j → a < x j) :
    0 ≤ slack h A x i a := by
  have hy := rank_update ho.1 ha i hl hr
  have h₀ := sub_nonneg.mpr (ho.2 _ hy)
  rw [gap h A ho.1 hy hz,sum_eq_single i] at h₀
  · have ht := nonneg_of_mul_nonneg_left h₀ (amplify hy.1 (overlap hy hz) i)
    rwa [Function.update_self] at ht
  · intro j _ hji
    rw [Function.update_of_ne hji,slack_self h A ho.1.1,zero_mul]
  · simp

theorem alt {i j : Fin d} (he : j.val = i.val + 1) : signs i = -signs j := by
  rw [signs,signs,show d-1-i.val = d-1-j.val+1 by omega,pow_succ,mul_neg_one]

theorem bounded_from (ho : Optimal D h A z x) (hz : ExteriorTo D z)
    (hh : ∀ a ∈ D, 0 ≤ h a) (hA : 0 ≤ A) {a : ℝ} (ha : a ∈ D) (he : ∃ i, x i ≤ a) :
    |eval a (contact h A x)| ≤ h a := by
  by_cases hit : ∃ j, x j = a
  · obtain ⟨j,rfl⟩ := hit
    rw [contact_node h A ho.1.1,abs_mul,signs_unit,one_mul,abs_of_nonneg (hh _ ha)]
  push Not at hit
  let s := univ.filter fun i => x i ≤ a
  have hs : s.Nonempty := he.imp fun i hi => mem_filter.mpr ⟨mem_univ _,hi⟩
  let i := s.max' hs
  have hi := (mem_filter.mp (max'_mem s hs)).2
  change x i ≤ a at hi
  have hl : ∀ j, j < i → x j < a := fun _ hj => (ho.1.1 hj).trans_le hi
  have hr : ∀ j, i < j → a < x j := by
    intro j hj
    exact lt_of_not_ge fun hn => hj.not_ge (le_max' s _ (mem_filter.mpr ⟨mem_univ _,hn⟩))
  have h₁ := exchange ho hz ha i hl hr
  unfold slack at h₁
  by_cases hn : i.val + 1 < d
  · let j : Fin d := ⟨i.val+1,hn⟩
    have h₂ := exchange ho hz ha j
      (fun k hk => (ho.1.1.monotone (show k ≤ i by change k.val < i.val+1 at hk; omega)).trans_lt
        (hi.lt_of_ne (hit i))) (fun k hk => hr k (show i < k by change i.val+1 < k.val at hk; omega))
    rw [slack,show signs j = -signs i from neg_eq_iff_eq_neg.mp (alt (i:=i) (j:=j) rfl).symm] at h₂
    rw [← one_mul |eval _ _|,← signs_unit i,← abs_mul]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have hxa (k : Fin d) : x k < a :=
      (ho.1.1.monotone (show k ≤ i by omega)).trans_lt (hi.lt_of_ne (hit i))
    rw [signs,show d - 1 - i.val = 0 by omega,pow_zero,one_mul] at h₁
    have hp := radius_nn hh hA ho.1 hxa
    rw [← contact_radius h A ho.1.1 hxa] at hp
    rw [abs_of_nonneg hp]
    exact sub_nonneg.mp h₁

theorem ordered_slack (ho : Optimal D h A z x) (hz : ExteriorTo D z)
    (hh : ∀ a ∈ D, 0 ≤ h a) (hA : 0 ≤ A) (hy : Design D y)
    (he : ∀ j, ∃ i, x i ≤ y j) (j : Fin d) : 0 ≤ slack h A x j (y j) := by
  apply sub_nonneg.mpr
  refine (le_abs_self _).trans ?_
  rw [abs_mul,signs_unit,one_mul]
  exact bounded_from ho hz hh hA (hy.2 j) (he j)

theorem shared (ho : Optimal D h A z x) (hz : ExteriorTo D z)
    (hh : ∀ a ∈ D, 0 ≤ h a) (hA : 0 ≤ A) {u : ℝ}
    (ho' : Optimal D h A u y) (hu : ExteriorTo D u)
    (he : ∀ j, ∃ i, x i ≤ y j) : contact h A x = contact h A y := by
  have h₀ := sub_nonpos.mpr (ho'.2 _ ho.1)
  rw [gap h A ho.1 ho'.1 hu] at h₀
  have hn (j : Fin d) (_ : j ∈ univ) : 0 ≤ slack h A x j (y j) * |weight y j u| :=
    mul_nonneg (ordered_slack ho hz hh hA ho'.1 he j) (abs_nonneg _)
  have heq := (sum_eq_zero_iff_of_nonneg hn).mp (le_antisymm h₀ (sum_nonneg hn))
  have heval (i : Fin d) : eval (y i) (contact h A x) = signs i * h (y i) := by
    have h₁ := (mul_eq_zero.mp (heq i (mem_univ _))).resolve_right
      (amplify ho'.1.1 (overlap ho'.1 hu) i).ne'
    rw [slack,sub_eq_zero] at h₁
    rw [h₁,← mul_assoc,signs_sq,one_mul]
  rw [contact_change h A ho.1.1 ho'.1.1]
  simp_rw [heval]
  rfl

theorem unique_contact (ho : Optimal D h A z x) (hz : ExteriorTo D z)
    (hh : ∀ a ∈ D, 0 ≤ h a) (hA : 0 ≤ A) {u : ℝ}
    (ho' : Optimal D h A u y) (hu : ExteriorTo D u) :
    contact h A x = contact h A y := by
  by_cases he : ∀ j, ∃ i, x i ≤ y j
  · exact shared ho hz hh hA ho' hu he
  push Not at he
  obtain ⟨j,hj⟩ := he
  exact (shared ho' hu hh hA ho hz (fun i => ⟨j,(hj i).le⟩)).symm

open Classical in
def menu (D : Finset ℝ) (d : ℕ) : Finset (Fin d → ℝ) :=
  (Set.Finite.pi' (t := fun _ : Fin d => (D : Set ℝ)) (fun _ => D.finite_toSet)).toFinset.filter
    StrictMono

theorem mem_menu : x ∈ menu D d ↔ Design D x := by
  classical
  simp [menu,Design,and_comm]

theorem extend_design (hd : d ≤ D.card) {S : Finset ℝ} (hs : S ⊆ D) (hn : S.card ≤ d) :
    ∃ x : Fin d → ℝ, Design D x ∧ ∀ a ∈ S, ∃ i, x i = a := by
  obtain ⟨T,ht,ht',hc⟩ := exists_subsuperset_card_eq hs hn hd
  refine ⟨T.orderEmbOfFin hc,⟨(T.orderEmbOfFin hc).strictMono,
    fun i => ht' (orderEmbOfFin_mem _ _ i)⟩,?_⟩
  intro a ha
  have hm := ht ha
  rw [← image_orderEmbOfFin_univ T hc] at hm
  obtain ⟨i,_,hi⟩ := mem_image.mp hm
  exact ⟨i,hi⟩

theorem best (h : ℝ → ℝ) (A z : ℝ) (hd : d ≤ D.card) :
    ∃ x : Fin d → ℝ, Optimal D h A z x := by
  obtain ⟨x,hx,_⟩ := extend_design hd (empty_subset D) (by simp)
  obtain ⟨y,hy,hmin⟩ := exists_min_image (menu D d) (fun x => radius h A x z)
    ⟨x,mem_menu.mpr hx⟩
  exact ⟨y,mem_menu.mp hy,fun u hu => hmin u (mem_menu.mpr hu)⟩

theorem universal (ho : Optimal D h A z x) (hz : ExteriorTo D z)
    (hh : ∀ a ∈ D, 0 ≤ h a) (hA : 0 ≤ A) {u : ℝ} (hu : ExteriorTo D u) :
    Optimal D h A u x := by
  have hd : d ≤ D.card := by
    have h₀ : univ.image x ⊆ D := image_subset_iff.mpr fun i _ => ho.1.2 i
    simpa [card_image_of_injective _ ho.1.1.injective] using card_le_card h₀
  obtain ⟨y,hy⟩ := best h A u hd
  refine ⟨ho.1,fun t ht => le_trans (le_of_eq ?_) (hy.2 t ht)⟩
  rw [← contact_radius h A ho.1.1 (overlap ho.1 hu),unique_contact ho hz hh hA hy hu,
    contact_radius h A hy.1.1 (overlap hy.1 hu)]

end Exterior
