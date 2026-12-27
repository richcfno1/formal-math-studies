import Labels

/-! A nonsymmetric stability bound at the first positive-price profile.
Each individual rebate is squeezed when the first-profile bound is nearly tight. -/

noncomputable section
namespace Rebate
open Finset

variable {n m s d k : ℕ} {t b : ℝ}

theorem cheapest (A : Finset ℕ) (f : Bids) (h : s ≤ A.card) :
    ∃ S ⊆ A, S.card = s ∧ A.card * (∑ i ∈ S, f i) ≤ s * ∑ i ∈ A, f i := by
  by_cases hs : s = 0
  · subst s; exact ⟨∅,empty_subset _,rfl,by simp⟩
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases h.eq_or_lt with he|he
    · exact ⟨A,Subset.refl _,he.symm,by rw [he]⟩
    obtain ⟨i,hi,hm⟩ := A.exists_max_image f (card_pos.mp (by omega))
    have hn := card_erase_add_one hi
    have hn' : ((A.erase i).card:ℝ) = A.card - 1 := by
      have h' : ((A.erase i).card:ℝ)+1 = A.card := by exact_mod_cast hn
      linarith
    obtain ⟨S,hS,hc,he'⟩ := ih _ (erase_ssubset hi) (by omega)
    refine ⟨S,hS.trans (erase_subset _ _),hc,?_⟩
    have hp : (0:ℝ) < (A.erase i).card := by exact_mod_cast (show 0 < (A.erase i).card by omega)
    have hu := sum_le_card_nsmul A f (f i) hm
    rw [nsmul_eq_mul] at hu
    have h₁ := mul_le_mul_of_nonneg_left he' (show (0:ℝ) ≤ A.card by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ s by positivity)
    apply le_of_mul_le_mul_left _ hp
    have ha := A.sum_erase_add f hi
    rw [show (∑ j ∈ A.erase i, f j) = (∑ j ∈ A, f j) - f i by linarith] at h₁
    rw [hn'] at h₁ ⊢
    linarith only [h₁,h₂]

theorem squeeze {A : Finset ℕ} {f : Bids} {T : ℝ} {i : ℕ}
    (hi : i ∈ A) (hs : 0 < s) (hn : s < A.card) (hb : ∑ j ∈ A, f j ≤ 1)
    (h : ∀ S ⊆ A, S.card = s → T ≤ ∑ j ∈ S, f j) :
    (A.card-1:ℝ)*T ≤ s*(1-f i) ∧
    (A.card-1:ℝ)*T ≤ (A.card-s:ℝ)*f i + (s-1:ℝ) := by
  have hc := card_erase_add_one hi
  have ht : ((A.erase i).card:ℝ)+1 = A.card := by exact_mod_cast hc
  have he := A.sum_erase_add f hi
  have hx : ∑ j ∈ A.erase i, f j ≤ 1 - f i := by linarith
  have hp : 0 ≤ (s:ℝ)-1 := by
    have : (1:ℝ) ≤ s := by exact_mod_cast hs
    linarith
  constructor
  · obtain ⟨S,hS,hs',hw⟩ := cheapest (A.erase i) f (s := s) (by omega)
    have hl := mul_le_mul_of_nonneg_left (h S (hS.trans (erase_subset _ _)) hs')
      (show (0:ℝ) ≤ (A.erase i).card by positivity)
    rw [show (A.card-1:ℝ) = (A.erase i).card by linarith]
    exact hl.trans (hw.trans (mul_le_mul_of_nonneg_left hx (by positivity)))
  · obtain ⟨S,hS,hs',hw⟩ := cheapest (A.erase i) f (s := s-1) (by omega)
    have hi' : i ∉ S := fun h => (mem_erase.mp (hS h)).1 rfl
    have hl := h (insert i S) (insert_subset hi (hS.trans (erase_subset _ _)))
      (by rw [card_insert_of_notMem hi']; omega)
    rw [sum_insert hi'] at hl
    rw [Nat.cast_sub hs,Nat.cast_one] at hw
    have hh := mul_le_mul_of_nonneg_left hl
      (show (0:ℝ) ≤ (A.erase i).card by positivity)
    rw [show ((A.erase i).card:ℝ) = A.card-1 by linarith] at hh hw
    linarith only [hh,hw,mul_le_mul_of_nonneg_left hx hp]

variable {F : NamedRule} {T : ℝ}

theorem winners_zero (h : Named n m s T F) (hm : m < n) (σ : Labels n) {i : ℕ}
    (hi : i < m+1) : pay F σ (m+1) i = 0 := by
  let τ := σ * Equiv.swap (⟨i,hi.trans_le hm⟩ : Fin n) ⟨m,hm⟩
  have he : pay F σ (m+1) i = pay F τ (m+1) m :=
    pay_swap F σ (hi.trans_le hm) hm (by
      intro j; simp only [mem_erase,mem_range,exchange]; split_ifs <;> omega)
  have h₀ : (range (m+1)).erase m = (range m).erase m := by
    ext j; simp only [mem_erase,mem_range]; omega
  have h₁ := h.budget τ m hm.le
  rw [step,ite_eq_right (lt_irrefl m)] at h₁
  have hu := (single_le_sum (f := pay F τ m)
    (fun j hj => h.nn τ m hm.le j (mem_range.mp hj)) (mem_range.mpr hm)).trans h₁
  rw [he]
  exact (show pay F τ (m+1) m = pay F τ m m by simp only [pay,h₀]).trans
    (le_antisymm hu (h.nn τ m hm.le m hm))

def losers (n m : ℕ) := range n \ range (m+1)

theorem labeled_stability (h : Named n m s T F) (hk : m+1 < s) (hs : s < n)
    (σ : Labels n) {i : ℕ} (hi : i ∈ losers n m) :
    let x := pay F σ (m+1) i
    let L := (n:ℝ)-(m+1)
    let c := (s:ℝ)-(m+1)
    (L-1)*T ≤ c*(1-x) ∧ (L-1)*T ≤ (L-c)*x + (c-1) := by
  have hm : m < n := by omega
  have h₀ : ∑ j ∈ range (m+1), pay F σ (m+1) j = 0 :=
    sum_eq_zero fun j hj => winners_zero h hm σ (mem_range.mp hj)
  have hc : (losers n m).card = n-(m+1) := by
    rw [losers,card_sdiff_of_subset (range_mono hm),card_range,card_range]
  have hb : ∑ j ∈ losers n m, pay F σ (m+1) j ≤ 1 := by
    have he := h.budget σ (m+1) hm
    rw [← sum_sdiff (range_mono hm),h₀,add_zero,step,ite_eq_left (Nat.lt_succ_self _)] at he
    exact he
  have hu : ∀ S ⊆ losers n m, S.card = s-(m+1) → T ≤ ∑ j ∈ S, pay F σ (m+1) j := by
    intro S hS he
    have hd : Disjoint S (range (m+1)) :=
      disjoint_left.mpr fun _ h' => (mem_sdiff.mp (hS h')).2
    have hp := h.kept σ (m+1) hm (S ∪ range (m+1))
      ⟨union_subset (hS.trans sdiff_subset) (range_mono hm),
        by rw [card_union_of_disjoint hd,he,card_range]; omega⟩
    rwa [step,ite_eq_left (Nat.lt_succ_self _),mul_one,sum_union hd,h₀,add_zero] at hp
  have hx := squeeze hi (s := s-(m+1)) (by omega) (by omega) hb hu
  rw [hc,Nat.cast_sub hm,Nat.cast_sub hk.le,Nat.cast_add,Nat.cast_one] at hx
  simpa only [Nat.cast_succ] using hx

theorem squeeze_exact {L c x : ℝ} (hc : 0 < c) (hL : c < L)
    (h₁ : (L-1)*(c/L) ≤ c*(1-x))
    (h₂ : (L-1)*(c/L) ≤ (L-c)*x + (c-1)) : x = 1/L := by
  have hp := hc.trans hL
  field_simp at h₁ h₂
  apply (eq_div_iff hp.ne').mpr
  exact le_antisymm (by linarith)
    (le_of_mul_le_mul_left (by linarith) (sub_pos.mpr hL))

theorem delivery_rigidity (h : Named n m s (optimum n m s) F)
    (hk : m+1 < s) (hd : m+1+1+s ≤ n) (σ : Labels n) {i : ℕ} (hi : i ∈ losers n m) :
    pay F σ (m+1) i = 1/((n:ℝ)-(m+1)) := by
  have hs : s < n := by omega
  have he := labeled_stability h hk hs σ hi
  have hv : optimum n m s = ((s:ℝ)-(m+1))/(n-(m+1)) := by
    rw [optimum,saturation hk hs.le (Nat.succ_pos _) hd,Nat.cast_add,Nat.cast_one]
  rw [hv] at he
  have hc : (m:ℝ)+1 < s := by exact_mod_cast hk
  have hn : (s:ℝ) < n := by exact_mod_cast hs
  exact squeeze_exact (by linarith) (by linarith) he.1 he.2

end Rebate
