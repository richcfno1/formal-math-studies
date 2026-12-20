import Layers

noncomputable section
namespace Cera
open Finset Filter Topology

def hit (d n : ℕ) : ℕ :=
  if d ≤ 2*(n%d) ∧ n%d+1 < d then 1 else 0

def credit (D : ℕ → ℕ) (K n : ℕ) : Prop :=
  ∃ r : ℕ, K ≤ ∑ i ∈ range r, hit (D i) n

def debt (p H l i : ℕ) : ℕ := if p ≤ H ∧ i < H then l else 0

variable {U : Sequence} {p l n d H i M : ℕ}

theorem last_residue (hd : 0 < d) (h : d ∣ n+1) : n%d+1 = d := by
  have he : d ∣ n%d+1 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod,← Nat.dvd_iff_mod_eq_zero]
    exact h
  have h₁ := Nat.mod_lt n hd
  have h₂ := Nat.le_of_dvd (Nat.succ_pos _) he
  omega

theorem split_layer (hd : 0 < d) (m n : ℕ) :
    m*n/d = m*(n/d) + m*(n%d)/d := by
  have he : m*n = m*(n%d) + d*(m*(n/d)) := by
    rw [mul_left_comm d,← mul_add,Nat.mod_add_div]
  rw [he,Nat.add_mul_div_left _ _ hd,add_comm]

theorem surplus (hl : 0 < l) (hd : 0 < d) :
    hit d n ≤ (l+1)*(n%d)/d := by
  unfold hit
  split
  · rename_i h
    rw [Nat.le_div_iff_mul_le hd,one_mul]
    exact h.1.trans (Nat.mul_le_mul_right _ (by omega))
  · exact Nat.zero_le _

theorem layer (hl : 0 < l) (hd : 0 < d) (hx : d ≤ l → p ≤ H ∧ i < H) :
    (l+1)*(n/d) + l*(if d ∣ n+1 then 1 else 0) + hit d n ≤
      (l+1)*n/d + debt p H l i := by
  rw [split_layer hd]
  by_cases hs : d ∣ n+1
  · have hr := last_residue hd hs
    have ht : hit d n = 0 := by unfold hit;split <;> omega
    rw [ite_eq_left hs,mul_one,ht,add_zero]
    by_cases h : d ≤ l
    · rw [debt,ite_eq_left (hx h)]
      exact Nat.add_le_add_right (Nat.le_add_right _ _) _
    · have he : l ≤ (l+1)*(n%d)/d := by
        rw [Nat.le_div_iff_mul_le hd]
        nlinarith [congrArg (l*·) hr]
      omega
  · rw [ite_eq_right hs,mul_zero,add_zero]
    have := surplus (n:=n) hl hd
    omega

theorem debt_sum (p H l : ℕ) (h : H ≤ M) :
    ∑ i ∈ range M, debt p H l i = if p ≤ H then H*l else 0 := by
  by_cases hp : p ≤ H
  · have he : (range M).filter (· < H) = range H := by ext i;simp;omega
    simp only [debt,hp,true_and,ite_true,← sum_filter,he,sum_const,card_range,smul_eq_mul]
  · simp [debt,hp]

theorem Ranked.valuation {w : ℕ} (hr : Ranked U p) (hp : p.Prime) (hu : Valid U)
    (hl : 0 < l) (hw : 0 < w) (h : p ≤ fac U l + w → credit hr.d (fac U l*l+w) n) :
    (l+1)*v p (fac U n) + l*v p (U (n+1)).natAbs + v p w ≤ v p (fac U ((l+1)*n)) := by
  let H := fac U l
  obtain ⟨r,h₁⟩ : credit hr.d ((if p ≤ H then H*l else 0) + v p w) n := by
    by_cases he : p ≤ H+w
    · obtain ⟨r,hr₀⟩ := h he
      refine ⟨r,le_trans (Nat.add_le_add ?_ (v_bound hp hw)) hr₀⟩
      split <;> simp [H]
    · have hz : v p w = 0 := Nat.factorization_eq_zero_of_not_dvd
        (Nat.not_dvd_of_pos_of_lt hw (by omega))
      rw [ite_eq_right (show ¬p ≤ H by omega),hz,zero_add]
      exact ⟨0,Nat.zero_le _⟩
  let M := H + r + fac U n + (U (n+1)).natAbs + fac U ((l+1)*n)
  have hrM : r ≤ M := by unfold M;omega
  have hHM : H ≤ M := by unfold M;omega
  have h₂ : (if p ≤ H then H*l else 0) + v p w ≤ ∑ i ∈ range M, hit (hr.d i) n :=
    h₁.trans (sum_le_sum_of_subset (range_mono hrM))
  have h₃ := sum_le_sum (s:=range M) fun i _ =>
    layer (n:=n) (p:=p) (i:=i) (H:=H) hl (hr.pos i) (fun hs =>
      ⟨hr.index hu hs,lt_of_not_ge fun h' => (hr.escape hp hu h').not_ge hs⟩)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,debt_sum _ _ _ hHM,
    ← mul_sum,← mul_sum] at h₃
  rw [hr.factorial hp hu (M:=M) (by unfold M;omega),
    hr.factorial hp hu (M:=M) (by unfold M;omega),
    v_sum hp (hu.pos (by omega)) (M:=M) (by unfold M;omega)]
  simp_rw [hr.test]
  omega

end Cera
