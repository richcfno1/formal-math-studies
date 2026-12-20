import Centers

noncomputable section
namespace SQ

def System (w : Word) (s : ℕ) : Prop := ∀ k, ∃ R, Profile w (3^(k+s)) (2^k) R

theorem system_t : System t 0 := fun k => ⟨_,profile_t k⟩
theorem system_x : System X 1 := fun k => ⟨_,profile_x k⟩

theorem large_grid (l s : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, ((l*2^k:ℕ):ℝ) ≤ ε*↑(3^(k+s):ℕ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*l/ε)
  have h := (div_lt_iff₀ he).mp hk
  have hh := mul_le_mul_of_nonneg_right h.le (show 0 ≤ (2:ℝ)^k by positivity)
  have hr : (k+2:ℝ)*2^k ≤ 2*3^k := by exact_mod_cast ratio_bound k
  have u := mul_le_mul_of_nonneg_right hr he.le
  have v : (3:ℝ)^k ≤ 3^(k+s) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_add_right k s)
  refine ⟨k,?_⟩
  push_cast
  nlinarith only [hh,u,mul_le_mul_of_nonneg_left v he.le,show 0 ≤ ε*2^k by positivity]

def Approx (P : Test) (w : Word) (p : ℕ) : Prop := ∀ ε : ℝ, 0 < ε →
  ∃ c C : ℝ, Close P w p c ε C ∧ Close (swap P) w p c ε C

theorem System.approx {w : Word} {s : ℕ} (hw : System w s)
    {P : Test} {l p : ℕ} (h : Local P l) (hp : Nat.Coprime 3 p) : Approx P w p := by
  intro ε he
  let δ := ε/2
  have hd : 0 < δ := half_pos he
  obtain ⟨k,hk⟩ := large_grid l s δ hd
  obtain ⟨R,pr⟩ := hw k
  have hc := ((show Nat.Coprime 3 2 by decide).pow_right k).mul_right hp
  obtain ⟨C,hC,H⟩ := cancellation δ hd _ hc
  have e : 2*δ = ε := by unfold δ; ring
  have hm : 0 < 3^(k+s) := Nat.pow_pos (by decide)
  have u := pr.close h (hp.pow_left _) hm hd hC hk H
  have v := pr.close h.swap_local (hp.pow_left _) hm hd hC hk H
  rw [e] at u
  rw [e,center_swap] at v
  exact ⟨_,_,u,v⟩

end SQ
