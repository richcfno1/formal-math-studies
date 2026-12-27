import Prices
import Mathlib.Tactic.NormNum

/-! Sharp examples on the real line, with no discreteness assumption. -/

noncomputable section
namespace Graft

def line : Tree ℝ where
  d x y := |x-y|
  self x := by simp
  symm x y := abs_sub_comm _ _
  nonneg x y := abs_nonneg _
  sep h := sub_eq_zero.mp (abs_eq_zero.mp h)
  triangle x y z := abs_sub_le _ _ _
  four a b c z := by
    rcases le_total b a with ha | ha <;> rcases le_total z c with hb | hb
    · rw [abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonneg (sub_nonneg.mpr hb)]
      exact le_max_of_le_right (by linarith [le_abs_self (a-z), neg_le_abs (b-c)])
    · rw [abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonpos (sub_nonpos.mpr hb)]
      exact le_max_of_le_left (by linarith [le_abs_self (a-c), neg_le_abs (b-z)])
    · rw [abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonneg (sub_nonneg.mpr hb)]
      exact le_max_of_le_left (by linarith [neg_le_abs (a-c), le_abs_self (b-z)])
    · rw [abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonpos (sub_nonpos.mpr hb)]
      exact le_max_of_le_right (by linarith [neg_le_abs (a-z), le_abs_self (b-c)])
  segment a b t ht hu := by
    rcases le_total b a with ha | ha
    · rw [abs_of_nonneg (sub_nonneg.mpr ha)] at hu ⊢
      refine ⟨a-t, ?_, ?_⟩
      · rw [abs_of_nonpos (by linarith : a-t-a ≤ 0)]
        ring
      · rw [abs_of_nonneg (by linarith : 0 ≤ a-t-b)]
        ring
    · rw [abs_of_nonpos (sub_nonpos.mpr ha)] at hu ⊢
      refine ⟨a+t, ?_, ?_⟩
      · rw [add_sub_cancel_left, abs_of_nonneg ht]
      · rw [abs_of_nonpos (by linarith : a+t-b ≤ 0)]
        ring

def tip : Bool → ℝ
  | false => -1
  | true => 1

def corridor : Instance ℝ Bool Bool Unit where
  U _ := ⟨tip, fun _ => 1⟩
  src _ := false
  dst _ := true
  need _ := 1

def uniform : Weights Bool Bool Unit := ⟨fun _ _ => 1, fun _ => 1,
  fun _ _ => zero_lt_one, fun _ => zero_le_one⟩

theorem corridor_threshold (r : ℝ) : priced line corridor uniform r ↔ (1:ℝ)/3 ≤ r := by
  constructor
  · rintro ⟨_, _, h⟩
    have hh := (necessary _ _ h).2 () false true false true
    norm_num [pairLimit, reachLimit, line, relaxed, uniform, corridor, tip, max_def] at hh
    linarith
  · intro h
    refine ⟨by linarith, fun _ => ⟨0,r⟩, fun u => ⟨by change 0 ≤ r; linarith, ?_⟩, fun _ => ?_⟩
    · intro i
      cases i <;> norm_num [reach, line, relaxed, corridor, uniform, tip]
    · norm_num [relaxed, corridor, uniform, gap, line]
      linarith

theorem corridor_price : price line corridor uniform = 1/3 := by
  have h (r : ℝ) := (price_iff line corridor uniform r).symm.trans (corridor_threshold r)
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

abbrev Mark := Cell Bool Bool Unit

def rescue : Mark → Bool → Bud ℝ
  | .inl (v,i), u => ⟨if v = u then -tip i else 0,0⟩
  | .inr _, _ => ⟨0,0⟩

theorem rescue_meets (c d : Mark) (h : d ≠ c) : meets line corridor (rescue c) d := by
  rcases c with (⟨(_|_),(_|_)⟩ | ⟨⟩) <;> rcases d with (⟨(_|_),(_|_)⟩ | ⟨⟩) <;>
    first | exact (h rfl).elim | norm_num [meets, line, corridor, rescue, reach, gap, tip]

theorem five_sharp :
    (¬ ∃ P, separated line corridor P) ∧
    ∀ S : Finset Mark, S.card ≤ 4 → supports line corridor S := by
  constructor
  · intro h
    obtain ⟨P,h⟩ := h
    have hh := (necessary _ _ h).2 () false true false true
    norm_num [corridor, tip, line, pairLimit, reachLimit, max_def] at hh
  · intro S hs
    have hh : S.card < (Finset.univ : Finset Mark).card := by
      rw [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_unit]
      omega
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hh
    refine ⟨rescue c, ?_, fun d hd => rescue_meets c d (fun he => hc (he ▸ hd))⟩
    intro v
    rcases c with (⟨u,i⟩ | ⟨⟩) <;> exact le_rfl

theorem loss_sharp (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ U W : Profile ℝ Unit,
      (∀ i, line.d (U.site i) (W.site i) + |U.cap i - W.cap i| = δ) ∧
      loss line (apex line U) (apex line W) = δ ∧
      gap line (apex line W) (apex line W) - gap line (apex line U) (apex line U) = 2*δ := by
  let F : ℝ → Profile ℝ Unit := fun r => ⟨fun _ => 0, fun _ => r⟩
  have hf (r : ℝ) : apex line (F r) = ⟨0,r⟩ := by
    apply unique _ _ (apex_optimal _ _)
    refine ⟨?_, (), (), ?_⟩
    · intro i
      simp [reach,line,F]
    · simp [active,reach,line,F]
  refine ⟨F 0,F δ,fun _ => ?_, ?_⟩
  · simp [F,line,abs_of_nonneg hδ]
  · rw [hf,hf]
    simp [gap, loss, line, abs_of_nonneg hδ, two_mul]

end Graft
