import Mixtures

/-! # Exact optimization at a binary interface -/
namespace Projective
open Finset Matrix
noncomputable section
variable {I : Type} {A : Matrix I (Fin 2) ℝ} {B : Matrix (Fin 2) I ℝ}
    {a : ℝ} {i j : I}

def polarity : Fin 2 → ℝ := ![1,-1]

theorem polarity_split : Split polarity := by
  refine ⟨?_,⟨0,rfl⟩,⟨1,rfl⟩⟩
  intro t; fin_cases t <;> simp [polarity]

theorem orient_corner (h : Exact A a) (ha : Interior a) :
    ∃ i j, gap A a i j 0 1 = 0 := by
  obtain ⟨hA,i,j,k,l,he⟩ := h
  have hne : k ≠ l := by
    intro e
    subst l
    have h' := mul_pos ha.1 (mul_pos (hA.1 i k) (hA.1 j k))
    unfold gap at he
    linarith
  fin_cases k <;> fin_cases l
  · exact (hne rfl).elim
  · exact ⟨i,j,he⟩
  · refine ⟨j,i,?_⟩
    change gap A a i j 1 0 = 0 at he
    unfold gap at he ⊢
    linarith only [he]
  · exact (hne rfl).elim

theorem corner_endpoints {s t : ℝ} (ha : Interior a) (hs : UnitBox s) (ht : UnitBox t)
    (he : (1+a)^2*((1+a*t)*(1-a*s)) - (1-a)^2*((1+a*s)*(1-a*t)) = 0) :
    s = 1 ∧ t = -1 := by
  have hp : 0 < 1-a^2 := by nlinarith [ha.1,ha.2]
  have h₁ := sub_nonneg.mpr hs.2
  have h₂ : 0 ≤ 1+t := by linarith [ht.1]
  have h₃ : (1-a^2)*((1-s)+(1+t)) + 2*a^2*(1-s)*(1+t) = 0 := by
    apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<2) ha.1).ne'
    linarith only [he]
  have h₄ : (1-s)+(1+t) ≤ 0 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₃,mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (sq_nonneg a)) h₁) h₂]
  constructor <;> linarith

theorem binary_rows (h : Exact A a) (ha : Interior a) :
    ∃ i j p w, Frame (A i) (A j) a p w polarity := by
  obtain ⟨i,j,he⟩ := orient_corner h ha
  obtain ⟨p,w,x,hf⟩ := frame_rows h.1 ha i j
  have e : x = polarity := by
    rw [gap,hf.2.2.2.1 1,hf.2.2.2.1 0,hf.2.2.2.2 0,hf.2.2.2.2 1] at he
    have hh := corner_endpoints ha (hf.2.2.1 0) (hf.2.2.1 1) (by
      apply mul_left_cancel₀ (mul_pos hf.1 (mul_pos (hf.2.1 0) (hf.2.1 1))).ne'
      linarith only [he])
    funext r
    fin_cases r
    · exact hh.1
    · exact hh.2
  exact ⟨i,j,p,w,e ▸ hf⟩

theorem binary_cols (h : Exact B a) (ha : Interior a) :
    ∃ i j p w, Frame (fun t => B t i) (fun t => B t j) a p w polarity := by
  have e : Exact Bᵀ a := by
    obtain ⟨hc,r,s,i,j,he⟩ := h
    exact ⟨transpose_cap hc,i,j,r,s,by simpa [gap,mul_comm (B s i)] using he⟩
  exact binary_rows e ha

theorem binary_optimum {J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {C : Matrix (Fin 2) J ℝ} (hA : Positive A) (hC : Positive C) :
    ∃ d : Fin 2 → ℝ, (∀ i, 0 < d i) ∧ tau (mix A C d) = tau A * tau C := by
  have h := (tau_exact hA).1
  have g := (tau_exact hC).1
  by_cases hp : 0 < tau A ∧ 0 < tau C
  · have ha : Interior (tau A) := ⟨hp.1,h.2.2.1⟩
    have hc : Interior (tau C) := ⟨hp.2,g.2.2.1⟩
    obtain ⟨i,j,p,u,hf⟩ := binary_rows (tau_exact hA) ha
    obtain ⟨k,l,q,v,hg⟩ := binary_cols (tau_exact hC) hc
    let d := fun t => (u t * v t)⁻¹
    have hd (t : Fin 2) : 0 < d t := inv_pos.mpr (mul_pos (hf.2.1 t) (hg.2.1 t))
    refine ⟨d,hd,?_⟩
    have he : Frame (stretch A d i) (stretch A d j) (tau A) p (fun t => u t*d t) polarity := by
      refine ⟨hf.1,fun t => mul_pos (hf.2.1 t) (hd t),hf.2.2.1,?_,?_⟩
      · intro t; simp only [stretch,of_apply,hf.2.2.2.1]; ring
      · intro t; simp only [stretch,of_apply,hf.2.2.2.2]; ring
    rw [mix, ← tau_stretch hA hd]
    apply (product_equality (pos_stretch hA hd) hC (by rw [tau_stretch hA hd]; exact hp.1) hp.2).mpr
    rw [tau_stretch hA hd]
    refine ⟨i,j,k,l,p,q,_,_,polarity,he,hg,polarity_split,?_⟩
    have e (t : Fin 2) : u t * d t * v t = 1 := by
      rw [mul_right_comm]
      exact mul_inv_cancel₀ (mul_pos (hf.2.1 t) (hg.2.1 t)).ne'
    simp [moment,link,e,Fin.sum_univ_two,polarity]
  · have he : tau A * tau C = 0 := by
      rcases h.2.1.eq_or_lt with h'|h'
      · rw [← h',zero_mul]
      · rw [show tau C = 0 from g.2.1.antisymm' (le_of_not_gt (fun e => hp ⟨h',e⟩)),mul_zero]
    let d := fun _ : Fin 2 => (1 : ℝ)
    have hd : ∀ i, 0 < d i := fun _ => one_pos
    refine ⟨d,hd,?_⟩
    have hh := submultiplicative (pos_stretch hA hd) hC
    rw [tau_stretch hA hd,he] at hh
    rw [he]
    exact hh.antisymm (tau_exact (pos_mul (pos_stretch hA hd) hC)).1.2.1

end
end Projective
