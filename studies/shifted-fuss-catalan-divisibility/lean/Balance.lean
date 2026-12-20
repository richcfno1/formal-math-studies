import Spacing

noncomputable section
namespace Ballot
open Finset Filter Topology

open Real
variable {m q p : ℕ}

def value (c : ℝ) (s : Finset ℕ) (p : ℕ) := c*(∏ t ∈ s, (t:ℝ))/(p:ℝ)^s.card

theorem value_pos {c : ℝ} (hc : 0 < c) {s : Finset ℕ} (hs : s ⊆ primes q m)
    (hp : p ∈ s) : 0 < value c s p := by
  have he (t : ℕ) (ht : t ∈ s) : 0 < (t:ℝ) := by
    exact_mod_cast ((mem_primes q).mp (hs ht)).2.1.pos
  exact div_pos (mul_pos hc (prod_pos he)) (pow_pos (he p hp) _)

theorem log_value {c : ℝ} (hc : 0 < c) {s : Finset ℕ} (hs : s ⊆ primes q m)
    (hp : p ∈ s) :
    log (value c s p) = log c + ∑ t ∈ s, (log t - log p) := by
  have he (t : ℕ) (ht : t ∈ s) : 0 < (t:ℝ) := by
    exact_mod_cast ((mem_primes q).mp (hs ht)).2.1.pos
  rw [value,log_div (mul_pos hc (prod_pos he)).ne' (pow_pos (he p hp) _).ne',
    log_mul hc.ne' (prod_pos he).ne',log_prod (fun t ht => (he t ht).ne'),log_pow,
    sum_sub_distrib,sum_const,nsmul_eq_mul,add_sub_assoc]

theorem cluster_bound (hm : 0 < m) {A B : Cluster q m} (hp : p ∈ A.members)
    {s : Finset ℕ} (hs : s ⊆ B.members) (hs' : s.card ≤ m^5) :
    |(∑ t ∈ s, (log t - log p)) - s.card*(log B.center-log A.center)| ≤ 2/(m:ℝ) := by
  have he : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hf : 0 < (m:ℝ) := by positivity
  rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  calc
    _ ≤ ∑ t ∈ s, |log t - log p - (log B.center-log A.center)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ s, 2/(m:ℝ)^7 := by
      apply sum_le_sum
      intro t ht
      have h₁ := abs_le.mp (log_near hm hp)
      have h₂ := abs_le.mp (log_near hm (hs ht))
      rw [abs_le,show 2/(m:ℝ)^7 = 2*(1/(m:ℝ)^7) by ring]
      constructor <;> linarith
    _ ≤ (m:ℝ)^5 * (2/(m:ℝ)^7) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs') (by positivity)
    _ = 2/(m:ℝ)^2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hf (by nlinarith)

theorem product_bound (hm : 0 < m) {A B : Cluster q m}
    {s t : Finset ℕ} (hs : s ⊆ A.members) (ht : t ⊆ B.members)
    (hs' : s.card ≤ m^5) (ht' : t.card ≤ m^5) (hd : Disjoint s t)
    {c d : ℝ} (hc : 0 < c)
    (ha : |t.card*(log B.center-log A.center) - (log d - log c)| ≤ 2*(16/(m:ℝ)))
    (hp : p ∈ s) :
    |log (value c (s ∪ t) p) - log d| ≤ 36/(m:ℝ) := by
  have hu : s ∪ t ⊆ primes q m := union_subset (hs.trans A.sub) (ht.trans B.sub)
  rw [log_value hc hu (mem_union_left _ hp),sum_union hd]
  have h₁ := cluster_bound hm (hs hp) hs hs'
  have h₂ := cluster_bound hm (hs hp) ht ht'
  rw [sub_self,mul_zero,sub_zero] at h₁
  rw [abs_le] at h₁ h₂ ha ⊢
  rw [show 36/(m:ℝ) = 18*(2/(m:ℝ)) by ring]
  rw [show 16/(m:ℝ) = 8*(2/(m:ℝ)) by ring] at ha
  constructor <;> linarith

theorem log_balance [NeZero q] {c d e : ℝ} (he : 0 < e) (hec : e < c) (hcd : c < d)
    (N : ℕ) : ∃ m > N, ∃ s : Finset ℕ, s ⊆ primes q m ∧ Odd s.card ∧
      ∀ p ∈ s, |log (value c s p) - log d| ≤ 36/(m:ℝ) ∨
        |log (value c s p) - log e| ≤ 36/(m:ℝ) := by
  have hc := he.trans hec
  obtain ⟨n,hn⟩ := exists_nat_gt (65536*(log d-log e+32))
  obtain ⟨m,hmax,A,B,hgap,hdis⟩ := two_clusters (q:=q) (max n N)
  have hm : 0 < m := by omega
  have hmr : 0 < (m:ℝ) := by positivity
  let δ := log B.center - log A.center
  obtain ⟨hlo,hhi⟩ := log_spacing hm hgap
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hlo
  have hcap : log c-log e + (log d-log c)+2*δ ≤ (m:ℝ)^5*δ := by
    have h₁ : (n:ℝ) < m := by exact_mod_cast (show n<m by omega)
    have h₂ : δ ≤ 16 :=
      hhi.trans ((div_le_iff₀ hmr).mpr (by
        have : (1:ℝ) ≤ m := by exact_mod_cast hm
        linarith))
    calc
      _ ≤ (m:ℝ)/65536 := by linarith
      _ = (m:ℝ)^5*(1/(65536*(m:ℝ)^4)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
  obtain ⟨i,j,_,_,hi,hj,hodd,hi',hj'⟩ := counts
    (sub_pos.mpr (log_lt_log he hec)) (sub_pos.mpr (log_lt_log hc hcd)) hδ hcap
  obtain ⟨s,hs,rfl⟩ := exists_subset_card_eq (hi.trans A.size)
  obtain ⟨t,ht,rfl⟩ := exists_subset_card_eq (hj.trans B.size)
  have hd := Disjoint.mono hs ht hdis
  refine ⟨m,by omega,s∪t,union_subset (hs.trans A.sub) (ht.trans B.sub),
    by rw [card_union_of_disjoint hd];exact hodd,?_⟩
  intro p hp
  rcases mem_union.mp hp with h|h
  · left
    exact product_bound hm hs ht hi hj hd hc (hj'.trans (by unfold δ;gcongr)) h
  · right
    rw [union_comm]
    apply product_bound hm ht hs hj hi hd.symm hc _ h
    rw [show (s.card:ℝ)*(log A.center-log B.center)-(log e-log c) =
      -((s.card:ℝ)*δ-(log c-log e)) by unfold δ;ring,abs_neg]
    exact hi'.trans (by unfold δ;gcongr)

end Ballot
