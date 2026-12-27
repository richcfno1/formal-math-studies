import Powers

/-! # Contraction, including the degenerate cases -/
namespace Projective
open Finset Matrix
variable {I J K : Type} {A : Matrix I J ℝ} {B : Matrix J K ℝ} {a b : ℝ}

theorem zero_rect (h : Cap A 0) (i j : I) (k l : J) :
    A i l*A j k = A i k*A j l := by
  have h1 := h.2.2.2 i j k l
  have h2 := h.2.2.2 i j l k
  unfold gap at h1 h2
  linarith

variable [Fintype J] [Nonempty J]

theorem zero_left (ha : Cap A 0) (hb : Positive B) : Cap (A*B) 0 := by
  obtain ⟨r⟩ := ‹Nonempty J›
  refine ⟨pos_mul ha.1 hb,le_rfl,zero_lt_one,?_⟩
  intro i j k l
  have h (t : K) : A j r * (A*B) i t = A i r * (A*B) j t := by
    simp only [Matrix.mul_apply,mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [← mul_assoc,← mul_assoc,mul_comm (A j r),zero_rect ha]
  have e : (A*B) i l * (A*B) j k = (A*B) i k * (A*B) j l := by
    apply mul_left_cancel₀ (ha.1 j r).ne'
    rw [← mul_assoc, h, ← mul_assoc (A j r), h]
    ring
  simp [gap,e]

omit [Fintype J] [Nonempty J] in
theorem transpose_cap (ha : Cap A a) : Cap Aᵀ a := by
  refine ⟨fun i j => ha.1 j i,ha.2.1,ha.2.2.1,?_⟩
  intro i j k l
  simpa only [gap,Matrix.transpose_apply,mul_comm (A l i)] using ha.2.2.2 k l i j

theorem cap_mul (ha : Cap A a) (hb : Cap B b) : Cap (A*B) (a*b) := by
  rcases ha.2.1.eq_or_lt with h|h
  · subst a; simpa using zero_left ha hb.1
  rcases hb.2.1.eq_or_lt with g|g
  · subst b
    have h₁ := zero_left (transpose_cap hb) (transpose_cap ha).1
    simpa [← Matrix.transpose_mul] using transpose_cap h₁
  exact product_cap ⟨h,ha.2.2.1⟩ ⟨g,hb.2.2.1⟩ ha hb

variable [Fintype I] [Nonempty I] [Fintype K] [Nonempty K]

theorem submultiplicative (ha : Positive A) (hb : Positive B) :
    tau (A*B) ≤ tau A * tau B :=
  exact_le (tau_exact (pos_mul ha hb)) (cap_mul (tau_exact ha).1 (tau_exact hb).1)

theorem product_equality (ha : Positive A) (hb : Positive B)
    (hp : 0 < tau A) (hq : 0 < tau B) :
    tau (A*B) = tau A * tau B ↔ ∃ i j k l p q u v x,
      Frame (A i) (A j) (tau A) p u x ∧
      Frame (fun t => B t k) (fun t => B t l) (tau B) q v x ∧
      Split x ∧ moment (link u v) x = 0 := by
  have h₁ := (tau_exact ha).1
  have h₂ := (tau_exact hb).1
  rw [← exact_product_iff ⟨hp,h₁.2.2.1⟩ ⟨hq,h₂.2.2.1⟩ h₁ h₂]
  exact ⟨fun e => e ▸ tau_exact (pos_mul ha hb),
    fun h => exact_unique (tau_exact (pos_mul ha hb)) h⟩

end Projective
