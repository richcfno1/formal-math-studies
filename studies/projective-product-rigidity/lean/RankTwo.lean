import Cascade
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # What the rank of the middle matrix detects -/
namespace Projective
open Finset Matrix
variable {I J : Type} [Fintype J] {B : Matrix I J ℝ} {b q : ℝ}
    {w x : I → ℝ} {z y : J → ℝ} {k l : J} {i j : I}

theorem shape_rank (he : ∀ i j, B i j = w i*z j*(1+b*x i*y j)) : B.rank ≤ 2 := by
  let L : Matrix I (Fin 2) ℝ := Matrix.of fun i t => if t = 0 then w i else w i*b*x i
  let R : Matrix (Fin 2) J ℝ := Matrix.of fun t j => if t = 0 then z j else z j*y j
  have e : B = L * R := by
    ext i j
    rw [he,Matrix.mul_apply,Fin.sum_univ_two]
    simp [L,R]
    ring
  rw [e]
  exact (rank_mul_le_left L R).trans (by simpa using rank_le_card_width L)

theorem small_minor (hr : B.rank ≤ 2) (i j m : I) (k l t : J) :
    B i k * B j l * B m t - B i k * B j t * B m l -
    B i l * B j k * B m t + B i l * B j t * B m k +
    B i t * B j k * B m l - B i t * B j l * B m k = 0 := by
  let M := B.submatrix ![i,j,m] ![k,l,t]
  have hm : M.rank ≤ 2 := (rank_submatrix_le _ _ _).trans hr
  have he : M.det = 0 := by
    by_contra hn
    rw [rank_of_det_ne_zero hn,Fintype.card_fin] at hm
    omega
  rw [det_fin_three] at he
  exact he

/-- When two spanning columns distinguish just two classes, each class
consists of proportional rows. -/
theorem same_rows (hb : Interior b) (hr : B.rank ≤ 2)
    (g : Frame (fun t => B t k) (fun t => B t l) b q w x)
    (hx : Split x) (hij : x i = x j) (t : J) : B i t * w j = B j t * w i := by
  obtain ⟨m,hm⟩ : ∃ m, x m ≠ x i := by
    obtain ⟨hs,⟨a,ha⟩,⟨c,hc⟩⟩ := hx
    rcases hs i with e|e
    · exact ⟨c,by rw [hc,e]; norm_num⟩
    · exact ⟨a,by rw [ha,e]; norm_num⟩
  have hk : ∀ r, B r k = q*w r*(1+b*x r) := g.2.2.2.1
  have hl : ∀ r, B r l = w r*(1-b*x r) := g.2.2.2.2
  have h := small_minor hr i j m k l t
  rw [hk i,hk j,hk m,hl i,hl j,hl m,← hij] at h
  have h₁ : 2*q*b*w m*(x i - x m) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) g.1.ne') hb.1.ne')
      (g.2.1 m).ne') (sub_ne_zero.mpr hm.symm)
  apply mul_left_cancel₀ h₁
  linarith only [h]

theorem opposite_labels (hb : Interior b) (hr : B.rank ≤ 2)
    (g : Frame (fun t => B t k) (fun t => B t l) b q w x) (hx : Split x)
    {p : ℝ} (f : Frame (B i) (B j) b p z y) (hy : Split y) : x i ≠ x j := by
  intro e
  obtain ⟨_,⟨r,hr'⟩,⟨s,hs⟩⟩ := hy
  have e₁ := same_rows hb hr g hx e r
  have e₂ := same_rows hb hr g hx e s
  rw [f.2.2.2.1 r,f.2.2.2.2 r,hr'] at e₁
  rw [f.2.2.2.1 s,f.2.2.2.2 s,hs] at e₂
  have h₁ : p*w j*(1+b) = w i*(1-b) := by
    apply mul_left_cancel₀ (f.2.1 r).ne'
    linarith only [e₁]
  have h₂ : p*w j*(1-b) = w i*(1+b) := by
    apply mul_left_cancel₀ (f.2.1 s).ne'
    linarith only [e₂]
  linarith only [h₁,h₂,mul_pos (mul_pos f.1 (g.2.1 j)) hb.1,mul_pos (g.2.1 i) hb.1]

end Projective
