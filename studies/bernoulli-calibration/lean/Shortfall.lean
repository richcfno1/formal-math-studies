import General

/-! Expected shortfall with arbitrary fractional selection of tied loss
scenarios. The primal and real-deductible formulas meet exactly. -/

noncomputable section
namespace Risk
open Finset

variable {A B : Finset ℕ} {P Q : Expect} {p C D : VectorR} {i j n : ℕ}
variable {α : ℝ} {w : Finset ℕ → ℝ}

def Selected (P : Expect) (α : ℝ) (w : Finset ℕ → ℝ) :=
  P w = α ∧ ∀ S, 0 ≤ w S ∧ w S ≤ 1

def payout (P : Expect) (w : Finset ℕ → ℝ) := P (fun S => S.card * w S)
def expense (P : Expect) (α z : ℝ) := α*z + P (fun S => max ((S.card:ℝ)-z) 0)
def expectedShortfall (P : Expect) (α : ℝ) (j : ℕ) := expense P α j / α

theorem integer_expense (P : Expect) (α : ℝ) (j : ℕ) :
    expense P α j = α*j + calls P j := rfl

theorem weak_duality (h : Law A P) (hw : Selected P α w) (z : ℝ) :
    payout P w ≤ expense P α z := by
  rw [expense,mul_comm α,← hw.1,← h.mul,← h.add]
  apply h.mono
  intro S _
  have h₀ := (hw.2 S).1
  have h₁ := (hw.2 S).2
  rcases le_total (S.card:ℝ) z with hs|hs
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hs h₀) (le_max_right _ _)
  · rw [max_eq_left (sub_nonneg.mpr hs)]
    linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hs)]

def selectedAt (j : ℕ) (x : ℝ) (S : Finset ℕ) :=
  (if j < S.card then 1 else 0) + x*(if S.card = j then 1 else 0)

theorem pivot (h : Law A P) (h₀ : 0 ≤ α) (h₁ : α ≤ 1) :
    ∃ j ≤ A.card, tail (calls P) j ≤ α ∧ α ≤ tail (calls P) j + atom (calls P) j := by
  have hv := h.valid (p := margin P) (fun _ _ => rfl)
  have hx : tail (calls P) A.card ≤ α := by
    rw [tail,hv.ends _ le_rfl,hv.ends _ (by omega),sub_self]; exact h₀
  have he : ∃ j, tail (calls P) j ≤ α := ⟨_,hx⟩
  refine ⟨Nat.find he,Nat.find_min' he hx,Nat.find_spec he,?_⟩
  cases hc : Nat.find he with
  | zero => rw [atom]; linarith
  | succ j =>
    have hh : α < tail (calls P) j :=
      lt_of_not_ge (Nat.find_min he (show j < Nat.find he by omega))
    rw [atom]; linarith

theorem tie_fraction {y z : ℝ} (h : y ≤ α) (h' : α ≤ y+z) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ y+x*z = α := by
  rcases (show 0 ≤ z by linarith).eq_or_lt with hz|hz
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  exact ⟨(α-y)/z,div_nonneg (sub_nonneg.mpr h) hz.le,(div_le_one hz).mpr (by linarith),
    by rw [div_mul_cancel₀ _ hz.ne']; ring⟩

theorem saddle (h : Law A P) (h₀ : 0 ≤ α) (h₁ : α ≤ 1) :
    ∃ j ≤ A.card, ∃ w, Selected P α w ∧ payout P w = expense P α j := by
  obtain ⟨j,hj,hu,hl⟩ := pivot h h₀ h₁
  obtain ⟨x,hx,hx',he⟩ := tie_fraction hu hl
  let w := selectedAt j x
  have hw : P w = α := by
    rw [h.tail,h.atom,← h.mul,← h.add] at he
    exact he
  refine ⟨j,hj,w,⟨hw,?_⟩,?_⟩
  · intro S
    unfold w selectedAt
    split_ifs <;> first | omega | constructor <;> linarith
  · rw [expense,mul_comm α,← hw,← h.mul,← h.add]
    apply h.congr
    intro S _
    unfold w selectedAt
    by_cases h₁ : j < S.card
    · have hl : (j:ℝ) ≤ S.card := by exact_mod_cast h₁.le
      rw [ite_eq_left h₁,ite_eq_right h₁.ne',max_eq_left (sub_nonneg.mpr hl)]
      ring
    · have hl : (S.card:ℝ) ≤ j := by exact_mod_cast le_of_not_gt h₁
      rw [ite_eq_right h₁,max_eq_right (sub_nonpos.mpr hl)]
      split
      next he => rw [he]; ring
      next => ring

def ShortfallValue (P : Expect) (α x : ℝ) :=
  (∃ w, Selected P α w ∧ payout P w / α = x) ∧
  (∀ w, Selected P α w → payout P w / α ≤ x) ∧
  (∃ j : ℕ, expectedShortfall P α j = x) ∧
  ∀ z : ℝ, x ≤ expense P α z / α

theorem es_exists (h : Law A P) (h₀ : 0 < α) (h₁ : α ≤ 1) :
    ∃ x, ShortfallValue P α x := by
  obtain ⟨j,_,w,hw,he⟩ := saddle h h₀.le h₁
  refine ⟨payout P w/α,⟨w,hw,rfl⟩,?_,⟨j,by rw [expectedShortfall,he]⟩,
    fun z => div_le_div_of_nonneg_right (weak_duality h hw z) h₀.le⟩
  intro v hv
  rw [he]
  exact div_le_div_of_nonneg_right (weak_duality h hv _) h₀.le

theorem es_mono {x y : ℝ} (h : calls P ≤ calls Q) (h₀ : 0 < α)
    (hx : ShortfallValue P α x) (hy : ShortfallValue Q α y) : x ≤ y := by
  obtain ⟨j,rfl⟩ := hy.2.2.1
  apply le_trans (hx.2.2.2 j)
  unfold expectedShortfall
  rw [integer_expense,integer_expense]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (h j)) h₀.le

end Risk
