import Unweighted

/-! Sharpness in every admissible integer order and minimum degree. -/

namespace OddCut

noncomputable section

def parts (N D : ℕ) (j : I) : ℕ := if j = 0 ∨ j = nx 0 then 3*D-N else N-2*D
abbrev Blow (N D : ℕ) := Σ i, Fin (parts N D i)
def label (N D : ℕ) (x : Blow N D) : I := x.1
def exampleRel (N D : ℕ) (x y : Blow N D) : Prop := Near x.1 y.1

variable {N D : ℕ}

theorem blow_card (ht : 3*N < 8*D) (hu : 5*D ≤ 2*N) : Fintype.card (Blow N D) = N := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Fin.sum_univ_five]
  norm_num [parts,nx]
  omega

theorem blow_size (hn : 0 < N) (ht : 3*N < 8*D) (hu : 5*D ≤ 2*N) :
    size (uniform N) (label N D) = bottom (D/(N:ℝ)) 0 := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  funext i
  unfold size mass avg
  rw [Fintype.sum_sigma]
  simp [label,uniform,cell,bit_dec,nsmul_eq_mul]
  unfold parts bottom
  split
  · rw [Nat.cast_sub (by omega)]
    push_cast
    unfold low
    rw [← mul_div_assoc,← div_self hp.ne',← sub_div]
    ring
  · rw [Nat.cast_sub (by omega)]
    push_cast
    unfold high
    rw [← mul_div_assoc,← div_self hp.ne',← sub_div]
    ring

theorem blow_attained (hn : 0 < N) (ht : 3*N < 8*D) (hu : 5*D ≤ 2*N) :
    Fixed (uniform N) (adj (exampleRel N D)) (D/(N:ℝ)) (low (D/(N:ℝ))^2) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hd := degree_fraction hn ht
  have hl : 0 < low (D/(N:ℝ)) := by unfold low; linarith
  have hupper : 5 * (D/(N:ℝ)) ≤ 2 := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    exact_mod_cast hu
  have hs : Function.Surjective (label N D) := by
    intro i
    exact ⟨⟨i,⟨0,by unfold parts; split <;> omega⟩⟩,rfl⟩
  have he := blow_size hn ht hu
  have hm : RingModel (uniform N) (full (label N D)) (label N D) (D/(N:ℝ)) :=
    full_model (uniform_prob hn (blow_card ht hu)) hs (by rw [he]; exact (bottom_data hl hupper).2)
  have hd' := (distance_min hm hl).mpr ⟨rfl,0,he⟩
  obtain ⟨x,hx⟩ := hs 0
  refine ⟨dense_of_model hm (hd'.symm ▸ sq_pos_of_pos hl),hd',x,?_⟩
  change avg _ (full (label N D) x) = _
  rw [full_row,hx,he]
  norm_num [nx,pv,bottom,low,high]
  ring

theorem simple_sharp (hn : 0 < N) (ht : 3*N < 8*D) (hu : 5*D ≤ 2*N) :
    let R := exampleRel N D
    Fintype.card (Blow N D) = N ∧ Free R ∧ ¬Bip R ∧
      (∀ x, D ≤ degree R x) ∧ (∃ x, D = degree R x) ∧
      (∀ b, 2*(3*D-N)^2 ≤ directed R b) ∧ (∃ b, 2*(3*D-N)^2 = directed R b) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  obtain ⟨hf,he,x,hx⟩ := blow_attained hn ht hu
  have hfree := hf.free
  have hodd := hf.odd
  rw [adj_supp] at hfree hodd
  have hd (y) : D ≤ degree (exampleRel N D) y := by
    have h := hf.degree y
    rw [degree_scale,div_le_div_iff_of_pos_right hp] at h
    exact_mod_cast h
  rw [degree_scale,div_left_inj₀ hp.ne'] at hx
  have hb := (simple_bounds hfree hodd hn (blow_card ht hu) hd ht).2.1
  obtain ⟨b,heq⟩ := distance_attained (uniform N) (adj (exampleRel N D))
  rw [loss_scale,he,low,div_eq_iff (mul_pos (by norm_num) (sq_pos_of_pos hp)).ne'] at heq
  refine ⟨blow_card ht hu,hfree,hodd,hd,⟨x,by exact_mod_cast hx.symm⟩,hb,b,?_⟩
  have he' : (2:ℝ) * ((↑(3*D-N:ℕ)):ℝ)^2 = directed (exampleRel N D) b := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [heq]
    have hh : (D/(N:ℝ))*N = D := div_mul_cancel₀ _ hp.ne'
    calc
      _ = 2 * (3*((D/(N:ℝ))*N)-N)^2 := by rw [hh]
      _ = _ := by ring
  exact_mod_cast he'

end
end OddCut
