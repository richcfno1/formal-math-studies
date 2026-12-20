import Sparsity

noncomputable section
namespace Campbell
open scoped Classical


variable {b d m n M N r s : ℕ}

theorem density_bound (hd : Safe b d) (hN : b^50 ≤ N) (hM : M^4 ≤ N) :
    M*(exceptions b d N).card ≤ N := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
  rw [mul_pow]
  exact (Nat.mul_le_mul hM (power_saving hd hN)).trans (by rw [← pow_succ'])

theorem log_block (hb : 2 ≤ b) (hl : b^m ≤ n) (hu : n < b^(m+1)) :
    Nat.log b n = m := by
  have hh : 0<n := lt_of_lt_of_le (by positivity) hl
  have h1 := Nat.le_log_of_pow_le hb hl
  have h2 := Nat.log_lt_of_lt_pow hh.ne' hu
  omega

def easy (b d m : ℕ) : Finset ℕ :=
  (Finset.Ico (b^m) (b^(m+1))).filter (fun n => cost b n ≤ m+m/(100*d))

theorem easy_count (hd : Safe b d) (hm : 50≤m) : (easy b d m).card ≤ b^(3*m/4) := by
  apply sparse hd hm
  intro n hn
  have hb := hd.two
  obtain ⟨hu,hc⟩ := Finset.mem_filter.mp hn
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hu
  have he := log_block hb hl hr
  exact ⟨lt_of_lt_of_le (by positivity) hl,he.le,by rwa [Short,he]⟩

theorem hard_exists (hd : Safe b d) (hm : 50≤m) :
    ∃ n : ℕ, b^m ≤ n ∧ n < b^(m+1) ∧ m+m/(100*d) < cost b n := by
  have hb := hd.two
  by_contra! h
  have he : easy b d m = Finset.Ico (b^m) (b^(m+1)) :=
    Finset.filter_eq_self.mpr (fun n hn => (Finset.mem_Ico.mp hn).elim (h n))
  have hu := easy_count hd hm
  rw [he,Nat.card_Ico,pow_succ] at hu
  have hz := Nat.pow_lt_pow_right hb (show 3*m/4 < m by omega)
  have := Nat.mul_le_mul_left (b^m) hb
  omega

theorem not_short (hd : Safe b d) (hm : 50≤m) :
    ∃ n : ℕ, b^m ≤ n ∧ Nat.log b n=m ∧ ¬ Short b d n := by
  obtain ⟨n,hl,hu,h⟩ := hard_exists hd hm
  have he := log_block hd.two hl hu
  exact ⟨n,hl,he,by rw [Short,he];omega⟩

/-- No uniform Brauer-style bound with a fixed block overhead survives for large r. -/
theorem defeats (hd : Safe b d) (h : 200*d ≤ r) (hM : M ≤ s) (hs : 0 < s) :
    ∃ n : ℕ, b^(r*s) ≤ n ∧ n < b^(r*(s+1)) ∧ (r+1)*s+M < cost b n := by
  have hb := hd.two
  have hp := hd.pos
  have hm : 50≤r*s := by nlinarith
  obtain ⟨n,hl,hu,hc⟩ := hard_exists hd hm
  have he : s+M ≤ r*s/(100*d) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    exact (Nat.mul_le_mul_right _ (show s+M ≤ 2*s by omega)).trans (by nlinarith)
  have hv : r*s+1 ≤ r*(s+1) := by rw [Nat.mul_succ];omega
  refine ⟨n,hl,hu.trans_le (Nat.pow_le_pow_right (by omega) hv),?_⟩
  rw [Nat.succ_mul];omega

end Campbell
