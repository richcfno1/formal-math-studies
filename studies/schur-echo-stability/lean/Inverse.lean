import Energy

open Finset
open scoped Classical
noncomputable section
namespace Echo
variable {a b m v w R p q : ℕ → ℝ} {n i j k : ℕ} {ε : ℝ}

def agree (n : ℕ) (a b : ℕ → ℝ) := ∀ j < n, a j = b j

theorem model_agree (h : agree n a b) :
    P a n = P b n ∧ Q a n = Q b n ∧ D a n = D b n := by
  induction n with
  | zero => simp [P,Q,D,pair]
  | succ n ih =>
    obtain ⟨hp,hq,hd⟩ := ih (fun i hi => h i (by omega))
    have hh := h n (by omega)
    refine ⟨funext fun i => ?_,funext fun i => ?_,?_⟩
    · rw [stepP,stepP,hp,hq,hh]
    · rw [stepQ,stepQ,hp,hq,hh]
    · rw [D,D,hd,hh]

theorem same_fit (h : Fit m a n) (he : agree n a b) : Fit m b n := by
  refine ⟨h.1,fun j hj => ?_⟩
  obtain ⟨hp,_,hd⟩ := model_agree (n := j) (a := a) (b := b) (fun i hi => he i (by omega))
  rw [← hp,← hd,← he j hj]
  exact h.2 j hj

def next (m a : ℕ → ℝ) (n : ℕ) := -row m (up (P a n)) (n+1) 0 / D a n

def solve (m : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | n+1 => fun i => if i = n then next m (solve m n) n else solve m n i

theorem unchanged (m : ℕ → ℝ) (n : ℕ) : agree n (solve m (n+1)) (solve m n) := by
  intro i hi
  simp [solve,hi.ne]

theorem extend_fit (h : Fit m (solve m n) n) (hp : 0 < D (solve m n) n) :
    Fit m (solve m (n+1)) (n+1) := by
  have he := unchanged m n
  refine ⟨h.1,fun j hj => ?_⟩
  rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|hlt
  · obtain ⟨hu,_,hd⟩ := model_agree he
    rw [hu,hd,show solve m (j+1) j = next m (solve m j) j by simp [solve],
      next,div_mul_cancel₀ _ hp.ne',add_neg_cancel]
  · exact (same_fit h (fun i hi => (he i hi).symm)).2 j hlt

theorem inverse_prefix (h : Fit m a n) (ha : ∀ i < n, |a i| < 1) :
    agree n (solve m n) a := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    have hu : ∀ i < n, |a i| < 1 := fun i hi => ha i (by omega)
    have he := ih (shorter h (Nat.le_succ n)) hu
    intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hlt
    · obtain ⟨hp,_,hd⟩ := model_agree he
      rw [show solve m (i+1) i = next m (solve m i) i by simp [solve],next,hp,hd,div_eq_iff (dpos hu).ne']
      linarith only [h.2 i (by omega)]
    · exact (unchanged m n i hlt).trans (he i hlt)

theorem decode_positive (hm : m 0 = 1) (h : Positive m n) :
    Fit m (solve m n) n ∧ ∀ i < n, |solve m n i| < 1 := by
  induction n with
  | zero => exact ⟨⟨hm,by simp⟩,by simp⟩
  | succ n ih =>
    obtain ⟨hf,hu⟩ := ih (pd_short h)
    have he := unchanged m n
    have hp := dpos hu
    have ht := extend_fit hf hp
    refine ⟨ht,fun i hi => ?_⟩
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hlt
    · have hpos := h (P (solve m (i+1)) (i+1)) ⟨i+1,le_rfl,by rw [leading]; norm_num⟩
      rw [monic_energy ht,D,(model_agree he).2.2] at hpos
      have hsq := pos_of_mul_pos_right hpos hp.le
      rw [abs_lt]
      constructor <;> nlinarith
    · rw [he i hlt]
      exact hu i hlt

end Echo
