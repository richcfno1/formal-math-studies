import Flatten

open Real
open Finset
open scoped Classical
noncomputable section
namespace PhaseLock
variable {I : Type*} {S T : Finset I} {s r l : ℝ} {y : I → ℝ}

variable {n m k : ℝ}

def tip (s r : ℝ) := s - 2*r

def level (n m k s r : ℝ) := s - r * ((n - 2*k)/(m-k))

def value (n m k s r : ℝ) :=
  (n-m)*arcsin s + k*arcsin (tip s r) + (m-k)*arcsin (level n m k s r)

theorem level_bounds (hn : n ≤ 2*m) (hk : 2*k ≤ n) (hm : k < m)
    (hr : 0 ≤ r) (s : ℝ) :
    tip s r ≤ level n m k s r ∧ level n m k s r ≤ s := by
  have h1 : 0 ≤ (n-2*k)/(m-k) := div_nonneg (by linarith) (by linarith)
  have h2 : (n-2*k)/(m-k) ≤ 2 := (div_le_iff₀ (by linarith : 0 < m-k)).mpr (by linarith)
  unfold level tip
  constructor <;> nlinarith

theorem mass_identity (hm : k < m) (n s r : ℝ) :
    k*tip s r + (m-k)*level n m k s r = m*s - n*r := by
  have hp := sub_pos.mpr hm
  unfold level tip
  field_simp
  ring

theorem sum_split [DecidableEq I] (ht : T ⊆ S) {u v : ℝ}
    (hy : ∀ i ∈ S, y i = if i ∈ T then u else v) (f : ℝ → ℝ) :
    (∑ i ∈ S, f (y i)) = T.card * f u + ((S.card : ℝ) - T.card) * f v := by
  have h1 : (∑ i ∈ T, f (y i)) = ∑ _i ∈ T, f u :=
    sum_congr rfl fun i hi => by rw [hy i (ht hi), ite_eq_left hi]
  have h2 : (∑ i ∈ S \ T, f (y i)) = ∑ _i ∈ S \ T, f v :=
    sum_congr rfl fun i hi => by
      rw [hy i (mem_sdiff.mp hi).1, ite_eq_right (mem_sdiff.mp hi).2]
  rw [← sum_sdiff ht, h1, h2, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_sdiff_of_subset ht, Nat.cast_sub (card_le_card ht), add_comm]

theorem flat_form {d : ℝ} (hy : Best l s S d y) (hl : -1 ≤ l) (hs : s ≤ 1)
    (ha : -l ≤ s) (hle : l ≤ s) :
    ∃ T ⊆ S, ∃ v ≤ s, ∀ i ∈ S, y i = if i ∈ T then l else v := by
  let T := S.filter (fun i => y i = l)
  refine ⟨T,filter_subset _ _,?_⟩
  by_cases h : ∃ i ∈ S, l < y i
  · obtain ⟨i,hi,hx⟩ := h
    refine ⟨y i,hy.1.1.2 i,fun j hj => ?_⟩
    by_cases hh : j ∈ T
    · rw [ite_eq_left hh]
      exact (mem_filter.mp hh).2
    · rw [ite_eq_right hh]
      have hn : y j ≠ l := fun he => hh (mem_filter.mpr ⟨hj,he⟩)
      exact free_unique hy hl hs ha hj hi (lt_of_le_of_ne (hy.1.1.1 j) (Ne.symm hn)) hx
  · refine ⟨l,hle,fun i hi => ?_⟩
    rw [ite_self]
    exact le_antisymm (le_of_not_gt (fun hp => h ⟨i,hi,hp⟩)) (hy.1.1.1 i)

theorem flat_estimate (hm : k < m) {v : ℝ}
    (hd : m*s - n*r ≤ k*tip s r + (m-k)*v) :
    value n m k s r ≤ (n-m)*arcsin s + (k*arcsin (tip s r) + (m-k)*arcsin v) := by
  have h1 : level n m k s r ≤ v := le_of_mul_le_mul_left
    (by linarith only [mass_identity hm n s r, hd]) (sub_pos.mpr hm)
  rw [value, add_assoc]
  exact add_le_add_right (add_le_add_right
    (mul_le_mul_of_nonneg_left (arcsin_le_arcsin h1) (by linarith)) _) _

theorem profile_lower (hn₀ : 0 ≤ n) (hn : n < 2*(S.card : ℝ)) (hs : s ≤ 1)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hb : ∀ i, tip s r ≤ y i ∧ y i ≤ s)
    (hd : S.card * s - n*r ≤ ∑ i ∈ S, y i) :
    ∃ k : ℕ, 2*(k : ℝ) ≤ n ∧ value n S.card k s r ≤
      (n-S.card)*arcsin s + angle S y := by
  have hl : -1 ≤ tip s r := by unfold tip; linarith
  have ha : -tip s r ≤ s := by unfold tip; linarith
  have he : tip s r ≤ s := by unfold tip; linarith
  have hh : y ∈ box (tip s r) s S (S.card * s - n*r) :=
    ⟨⟨fun i => (hb i).1, fun i => (hb i).2⟩, hd⟩
  obtain ⟨z,hz⟩ := best_exists hh
  obtain ⟨T,ht,v,hv,hf⟩ := flat_form hz hl hs ha he
  have hM : S.card * s - n*r ≤ ∑ i ∈ S, z i := hz.1.2
  rw [sum_split ht hf (fun x => x)] at hM
  have hT : (T.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card ht
  rcases hr.eq_or_lt with h0|hp
  · subst r
    have hy : angle S y = S.card * arcsin s := by
      have hy' : y = fun _ => s := funext fun i =>
        le_antisymm (hb i).2 (by simpa [tip] using (hb i).1)
      simp [hy', angle]
    refine ⟨0, by simp only [Nat.cast_zero]; linarith, ?_⟩
    simp [hy, value, level]
  have hk : 2*(T.card : ℝ) ≤ n := by
    apply le_of_mul_le_mul_right _ hp
    unfold tip at hM
    nlinarith [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hT)]
  refine ⟨T.card,hk,?_⟩
  have hh' := (hz.2 _ hh).1
  unfold angle at hh'
  rw [sum_split ht hf arcsin] at hh'
  exact (flat_estimate (by linarith) hM).trans (add_le_add_right hh' _)

end PhaseLock
