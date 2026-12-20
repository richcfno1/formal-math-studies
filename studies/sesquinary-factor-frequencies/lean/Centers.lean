import Windows

noncomputable section
namespace SQ
open Finset

def center (P : Test) (w : Word) (M : ℕ) : ℝ :=
  (∑ j ∈ range M, avg P w j) / M

theorem center_swap (P : Test) (w : Word) (M : ℕ) :
    center (swap P) w M = center P w M := by simp only [center,avg_swap]

variable {P : Test} {w : Word} {M p q l : ℕ} {R : ℕ → ℕ}

theorem Local.center_unit (h : Local P l) (w : Word) (hm : 0 < M) :
    center P w M ∈ Set.Icc 0 1 := by
  have hp : 0 < (M:ℝ) := by exact_mod_cast hm
  constructor
  · exact div_nonneg (sum_nonneg fun i _ => (h.avg_unit w i).1) hp.le
  · rw [center,div_le_iff₀ hp]
    have u : ∑ j ∈ range M, avg P w j ≤ ∑ _ ∈ range M, (1:ℝ) :=
      sum_le_sum fun j _ => (h.avg_unit w j).2
    simpa using u

def meas (P : Test) (w : Word) (p d i : ℕ) := P (tail w (p*i+d))

theorem decompose (P : Test) (w : Word) (hp : M.Coprime p) (hm : 0 < M) (d B : ℕ) :
    ∑ i ∈ range (M*B), (meas P w p d i - center P w M) =
    ∑ j ∈ range M, ∑ i ∈ range B,
      (meas P w p d (M*i+j) - avg P w ((p*j+d)%M)) := by
  have h : (M:ℝ) ≠ 0 := by positivity
  rw [tile]
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  rw [← mul_sum,permute hp hm d (avg P w),center]
  congr 1
  rw [mul_left_comm,mul_div_cancel₀ _ h]

theorem Profile.column (hw : Profile w M q R) (h : Local P l)
    (p d j B : ℕ) {U : ℝ} (hu : 0 ≤ U)
    (H : ∀ d, |∑ i ∈ range B, f (q*p*i+d)| ≤ U) :
    |∑ i ∈ range B, (meas P w p d (M*i+j) - avg P w ((p*j+d)%M))| ≤
      U + ↑(R ((p*j+d)%M+l)-R ((p*j+d)%M)) * (B:ℝ) := by
  have e (i : ℕ) : p*(M*i+j)+d = M*(p*i+(p*j+d)/M)+(p*j+d)%M := by
    rw [mul_add M,add_assoc (M*(p*i)),Nat.div_add_mod]
    ring
  simp only [meas,e]
  exact hw.row_bound h p _ _ B hu H

theorem Profile.grid (hw : Profile w M q R) (h : Local P l)
    (hp : M.Coprime p) (hm : 0 < M) (d B : ℕ) {U : ℝ} (hu : 0 ≤ U)
    (H : ∀ d, |∑ i ∈ range B, f (q*p*i+d)| ≤ U) :
    |∑ i ∈ range (M*B), (meas P w p d i - center P w M)| ≤
      M*U + ↑(l*q) * (B:ℝ) := by
  rw [decompose P w hp hm d B]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun j _ => hw.column h p d j B hu H).trans ?_)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_mul,
    permute hp hm d (fun j => ((R (j+l)-R j : ℕ):ℝ)),← Nat.cast_sum,hw.gap_sum]

def Close (P : Test) (w : Word) (p : ℕ) (c ε C : ℝ) : Prop :=
  ∀ d N, |∑ i ∈ range N, (meas P w p d i - c)| ≤ ε * N + C

theorem Profile.close (hw : Profile w M q R) (h : Local P l)
    (hp : M.Coprime p) (hm : 0 < M)
    {ε C : ℝ} (he : 0 < ε) (hc : 0 ≤ C) (hl : ((l*q:ℕ):ℝ) ≤ ε*M)
    (H : ∀ d B, |∑ i ∈ range B, f (q*p*i+d)| ≤ ε*B+C) :
    Close P w p (center P w M) (2*ε) (M*C+M) := by
  intro d N
  have u (B : ℕ) :
      |∑ i ∈ range (M*B), (meas P w p d i - center P w M)| ≤
      2*ε*↑(M*B)+(M:ℝ)*C := by
    refine (hw.grid h hp hm d B (by positivity : 0 ≤ ε*B+C) (fun a => H a B)).trans ?_
    rw [Nat.cast_mul M B]
    nlinarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg B)]
  have v := extend (H:=fun i => meas P w p d i - center P w M) hm (by positivity : 0 ≤ 2*ε)
    zero_le_one (fun _ => unit_gap (h.unit _) (h.center_unit _ hm)) u N
  simpa [add_assoc] using v

end SQ
