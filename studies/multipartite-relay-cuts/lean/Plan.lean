import Fabric

noncomputable section
namespace Relay
open Finset

open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] (G : Fabric I V) (Q : Quota I)

structure Safe (z : Plan I) : Prop where
  pos : ∀ i j, 0 ≤ z i j
  diag : ∀ i, z i i = 0
  row : ∀ i, 0 < G.rate i → ∑ j, z i j * mass G j = 1
  limits : ∀ i j, G.rate i*z i j + G.rate j*z j i ≤ Q.bound i j

def dispatch (x : Plan I) (i : I) := ∑ j, x i j

def normalize (x : Plan I) (i j : I) := x i j / (dispatch x i * mass G j)

variable {G Q} {x : Plan I}

theorem dispatched (h : Shares (target G) (budget G Q) x) (i : I) (h0 : 0 < G.rate i) :
    0 < dispatch x i :=
  (mul_pos (mass_pos G _) h0).trans_le (h.2.2 _)

theorem allocation_bound (h : Shares (target G) (budget G Q) x) (i j : I) :
    G.rate i * normalize G x i j * mass G i * mass G j ≤ x i j := by
  rcases (G.rate_nonneg i).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul,zero_mul]
    exact h.1 i j
  have hp := dispatched h i he
  have hj := mass_pos G j
  have hle : mass G i * G.rate i ≤ dispatch x i := h.2.2 _
  unfold normalize
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hle (h.1 i j)]

theorem safe_plan (h : Shares (target G) (budget G Q) x) : Safe G Q (normalize G x) := by
  constructor
  · intro i j
    have hp : 0 ≤ dispatch x i := sum_nonneg fun k _ => h.1 i k
    exact div_nonneg (h.1 _ _) (mul_nonneg hp (mass_pos G _).le)
  · intro i
    have ha := h.2.1 i i
    rw [budget_diag] at ha
    have hi : x i i = 0 := by linarith [h.1 i i]
    simp [normalize,hi]
  · intro i h0
    have hp := dispatched h i h0
    calc
      _ = ∑ j, (dispatch x i)⁻¹ * x i j := by
        apply sum_congr rfl
        intro j _
        have hj := mass_pos G j
        unfold normalize
        field_simp
      _ = 1 := by rw [← mul_sum]; exact inv_mul_cancel₀ hp.ne'
  · intro i j
    rw [← mul_le_mul_iff_left₀ (mass_pos G i),← mul_le_mul_iff_left₀ (mass_pos G j)]
    have hb := h.2.1 i j
    unfold budget at hb
    linarith [allocation_bound h i j,allocation_bound h j i]

theorem plan_of_cuts (h : Cuts (target G) (budget G Q)) : ∃ z, Safe G Q z := by
  obtain ⟨x,hx⟩ := (share_test (budget_nonneg G Q) (budget_sym G Q) (target G)).mpr h
  exact ⟨_,safe_plan hx⟩

end Relay
