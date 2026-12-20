import ValleyStep
import ValleySwap

open MeasureTheory Filter
namespace Peak
open scoped Classical
noncomputable section

theorem mass_endpoint (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    mass false (List.replicate n false) x = K (n+1) x 1 ∧
    mass true (List.replicate n false) x = rising n x 1 := by
  induction n generalizing x with
  | zero =>
    have hh : x < 1 → x ≠ 1 := ne_of_lt
    simp only [List.replicate_zero,mass,List.length_nil,vol,state,List.headD_nil,
      edge,Bool.false_eq_true,ite_false,ite_true,indicator,noTies,peaks,K,
      rising,Nat.factorial_zero,Nat.cast_one,div_one]
    by_cases he : x < 1
    · simp [he,hh he,not_lt.mpr hx.2]
    · simp [he,not_lt.mpr hx.2]
  | succ n ih =>
    rw [List.replicate_succ,mass_lower _ hx,mass_higher _ _ hx,
      ← kernel_rec n hx.1 zero_le_one,← rising_right n hx.2 le_rfl]
    constructor
    · apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hx.1]
      intro z hz
      have h := ih ⟨hz.1,hz.2.trans hx.2⟩
      exact congrArg₂ (· + ·) h.1 h.2
    · apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hx.2]
      exact fun z hz => (ih ⟨hx.1.trans hz.1,hz.2⟩).2

theorem mass_internal (n : ℕ) (p : List Bool) {f : ℝ → ℝ} (hf : Continuous f)
    (hp : ∀ z ∈ Set.Icc (0:ℝ) 1, mass false p z = f z)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    mass false (List.replicate n false ++ true::p) x = blend (K (n+1)) f x ∧
    mass true (List.replicate n false ++ true::p) x = blend (rising n) f x := by
  induction n generalizing x with
  | zero =>
    rw [List.replicate_zero,List.nil_append,mass_peak,mass_higher _ _ hx]
    constructor
    · simp [blend,K]
    · rw [← cut_left _ hx]
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le zero_le_one]
      intro z hz
      simp [rising,hp z hz,ite_mul]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,mass_lower _ hx,mass_higher _ _ hx,
      ← kernel_mix n hf hx.1,← rising_mix n hf hx.2]
    constructor
    · apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hx.1]
      intro z hz
      have h := ih ⟨hz.1,hz.2.trans hx.2⟩
      exact congrArg₂ (· + ·) h.1 h.2
    · apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hx.2]
      exact fun z hz => (ih ⟨hx.1.trans hz.1,hz.2⟩).2

theorem marks_len (D : List ℕ) (hd : profile D) : (marks D).length = D.sum-1 := by
  induction D with
  | nil => exact False.elim (hd.1 rfl)
  | cons d D ih =>
    have hd' := hd.2 d (by simp)
    cases D with
    | nil => simp [marks]
    | cons e t =>
      have he := hd.2 e (by simp)
      have hp : profile (e::t) := ⟨by simp,fun a ha => hd.2 _ (List.mem_cons_of_mem _ ha)⟩
      rw [marks,List.length_append,List.length_replicate,List.length_cons,ih hp,
        List.sum_cons,List.sum_cons,List.sum_cons]
      omega

theorem mass_chain (D : List ℕ) (hd : profile D) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    mass false (marks D) x = chain D x 1 := by
  induction D generalizing x with
  | nil => exact False.elim (hd.1 rfl)
  | cons d D ih =>
    have hd' := hd.2 d (by simp)
    have he : d-1+1=d := by omega
    cases D with
    | nil => rw [marks,chain,(mass_endpoint (d-1) hx).1,he]
    | cons e t =>
      have hp : profile (e::t) := ⟨by simp,fun a ha => hd.2 _ (List.mem_cons_of_mem _ ha)⟩
      have h := mass_internal (d-1) (marks (e::t))
        (f := fun z => chain (e::t) z 1) (chain_comp _ continuous_id continuous_const)
        (fun _ hz => ih hp hz) hx
      rw [marks,h.1,he,blend,chain_cons _ hp.1]

theorem mass_at_one (p : List Bool) : mass true p 1 = 0 := by
  cases p with
  | nil => simp [mass,vol,state,edge]
  | cons b p => rw [mass_higher _ _ (Set.right_mem_Icc.mpr zero_le_one),
      intervalIntegral.integral_same]

theorem valleys (D : List ℕ) (hd : profile D) :
    vol (D.sum - 1) (indicator (marks D) 1 1) = chain D 1 1 := by
  rw [← marks_len _ hd, mass_split,mass_at_one,add_zero,
    mass_chain _ hd (Set.right_mem_Icc.mpr zero_le_one)]

end
end Peak
