import Threshold

open Real
open Finset
open scoped Classical
noncomputable section
namespace PhaseLock
variable {n k : ℕ} {s r w : ℝ} {x : Fin n → ℝ}

def mix (s r p : ℝ) := value 1 1 p s r

def interval := Set.Icc (0 : ℝ) (1/2)

def Minimum (s r M : ℝ) :=
  (∀ p ∈ interval, M ≤ mix s r p) ∧ ∃ p ∈ interval, M = mix s r p

theorem mix_continuous (s r : ℝ) : ContinuousOn (mix s r) interval := by
  have hd : ∀ p ∈ interval, 1 - p ≠ 0 := by
    intro p hp
    linarith [show p ≤ 1/2 from hp.2]
  unfold mix value level
  fun_prop (disch := exact hd _ ‹_›)

theorem mix_minimum (s r : ℝ) : ∃ M, Minimum s r M := by
  obtain ⟨p,hp,h⟩ := isCompact_Icc.exists_isMinOn
    (show interval.Nonempty from ⟨0,le_rfl,by norm_num⟩) (mix_continuous s r)
  exact ⟨_, fun _ hi => h hi, p,hp,rfl⟩

theorem unpinned_scale (hn : 3 ≤ n) (hk : 2*k ≤ n) (s r : ℝ) :
    value n n k s r = n * mix s r (k / (n : ℝ)) := by
  have ha := size_real hn
  have hb := card_limit.mp hk
  have hp : 0 < (n : ℝ) := by linarith
  have hd : 0 < (n : ℝ) - k := by linarith
  have he : level 1 1 (k / (n : ℝ)) s r = level n n k s r := by
    unfold level
    have hq : 0 < 1 - (k : ℝ) / n := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
    field_simp
  unfold mix value
  rw [he]
  field_simp

theorem relax_lower (hn : 3 ≤ n) (hs : s ≤ 1) (hr : 0 ≤ r) (hrs : r ≤ s)
    {M : ℝ} (hM : Minimum s r M) : (n : ℝ)*M ≤ margin n s r := by
  have ha := size_real hn
  have hp : 0 < (n : ℝ) := by linarith
  obtain ⟨k,hk,he⟩ := margin_attained n s r
  obtain ⟨x,hx,i,hxi,hi⟩ := score_witness hn hk hr s
  let y := fun j => x j + (s-x i)
  have hy : ∀ j, tip s r ≤ y j ∧ y j ≤ s := by
    intro j
    unfold tip y
    constructor <;> linarith [(abs_le.mp (hx.2 j)).1,(abs_le.mp (hx.2 j)).2]
  have hmass : ((univ : Finset (Fin n)).card : ℝ)*s - n*r ≤ ∑ j, y j := by
    simp only [y, sum_add_distrib, hx.1, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp (hx.2 i)).2 hp.le]
  obtain ⟨j,hj,hv⟩ := profile_lower hp.le (by rw [card_univ,Fintype.card_fin]; linarith)
    hs hr hrs hy hmass
  rw [card_univ,Fintype.card_fin,sub_self,zero_mul,zero_add,unpinned_scale hn (card_limit.mpr hj)] at hv
  have ht : (j : ℝ) / n ∈ interval :=
    ⟨by positivity, (div_le_iff₀ hp).mpr (by linarith)⟩
  rw [he, ← hi]
  exact (mul_le_mul_of_nonneg_left (hM.1 _ ht) hp.le).trans hv


theorem floor_test (hn : 3 ≤ n) (hr : 0 ≤ r) {p : ℝ} (hp : p ∈ interval) (s : ℝ) :
    ∃ k : ℕ, 2*k ≤ n ∧
      score n k s r ≤ n*mix s r p + (arcsin s - arcsin (tip s r)) := by
  obtain ⟨hp0,hp1⟩ : 0 ≤ p ∧ p ≤ 1/2 := hp
  have hnr := size_real hn
  let k := ⌊n*p⌋₊
  have hk : (k : ℝ) ≤ n*p := Nat.floor_le (by positivity)
  have hk' : (n : ℝ)*p < k + 1 := Nat.lt_floor_add_one _
  have hk2 : 2*(k : ℝ) ≤ n := by nlinarith
  have hd : 0 < (n : ℝ)-1-k := by linarith
  have ht : (1-2*p)/(1-p) ≤ (n-2*(k : ℝ))/(n-1-k) := by
    rw [div_le_div_iff₀ (by linarith : 0 < 1-p) hd]
    nlinarith
  have hl : level n (n-1) k s r ≤ level 1 1 p s r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left ht hr) _
  have hu := (level_bounds (n := 1) (m := 1) (k := p) (by norm_num)
    (by linarith) (by linarith) hr s).1
  have ha := mul_le_mul_of_nonneg_left (arcsin_le_arcsin hl) hd.le
  have hb := mul_le_mul_of_nonneg_left (arcsin_le_arcsin hu) (sub_nonneg.mpr hk'.le)
  refine ⟨k, card_limit.mpr hk2, ?_⟩
  unfold score mix value
  linarith only [ha,hb]

theorem relax_bounds (hn : 3 ≤ n) (hs : s ≤ 1) (hr : 0 ≤ r) (hrs : r ≤ s)
    {M : ℝ} (hM : Minimum s r M) :
    (n : ℝ)*M ≤ margin n s r ∧
    margin n s r ≤ n*M + (arcsin s - arcsin (tip s r)) := by
  refine ⟨relax_lower hn hs hr hrs hM, ?_⟩
  obtain ⟨p,hp,rfl⟩ := hM.2
  obtain ⟨k,hk,h⟩ := floor_test hn hr hp s
  exact (margin_test.mp (le_refl _) k hk).trans h

theorem angle_budget (s r : ℝ) : arcsin s - arcsin (tip s r) ≤ π := by
  linarith [arcsin_le_pi_div_two s,neg_pi_div_two_le_arcsin (tip s r)]

theorem all_sizes_test (hs : s ≤ 1) (hr : 0 ≤ r) (hrs : r ≤ s) {d : ℝ} :
    (∀ n : ℕ, 3 ≤ n → Robust n s r (n*d)) ↔
      ∀ p ∈ interval, |d| ≤ mix s r p := by
  have aux (n : ℕ) (hn : 3 ≤ n) : Robust n s r (n*d) ↔ n*|d| ≤ margin n s r := by
    rw [robust_iff hn hs hr hrs, ← margin_test, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  constructor
  · intro h p hp
    by_contra! he
    obtain ⟨n,hn⟩ := exists_nat_gt (max (3 : ℝ) (π / (|d|-mix s r p)))
    obtain ⟨ht,hu⟩ := max_lt_iff.mp hn
    have h3 : 3 ≤ n := by exact_mod_cast ht.le
    rw [div_lt_iff₀ (sub_pos.mpr he)] at hu
    obtain ⟨k,hk,hv⟩ := floor_test h3 hr hp s
    have hl := margin_test.mp ((aux n h3).mp (h n h3)) k hk
    linarith only [hu,hv,hl,angle_budget s r]
  · intro h n hn
    obtain ⟨M,hM⟩ := mix_minimum s r
    obtain ⟨p,hp,he⟩ := hM.2
    have hh := h p hp
    rw [← he] at hh
    exact (aux n hn).mpr ((mul_le_mul_of_nonneg_left hh
      (Nat.cast_nonneg _)).trans (relax_lower hn hs hr hrs hM))

end PhaseLock
