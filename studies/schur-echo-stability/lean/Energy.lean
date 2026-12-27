import Contrast

open Finset
open scoped Classical
noncomputable section
namespace Echo
variable {a b m v w R p q : ℕ → ℝ} {n i j k : ℕ} {ε : ℝ}

def Positive (m : ℕ → ℝ) (N : ℕ) :=
  ∀ p : ℕ → ℝ, (∃ i ≤ N, p i ≠ 0) → 0 < form m p p N N

theorem reduce_size (h : p (n+1) = 0) :
    form m p p (n+1) (n+1) = form m p p n n := by
  unfold form
  rw [sum_range_succ,h,zero_mul,add_zero]
  refine sum_congr rfl fun i _ => ?_
  unfold row
  rw [sum_range_succ,h,zero_mul,add_zero]

theorem pd_short (h : Positive m (n+1)) : Positive m n := by
  rintro p ⟨i,hi,hp⟩
  let u := fun j => if j = n+1 then (0:ℝ) else p j
  have he : ∀ j ≤ n, u j = p j := fun j hj => ite_eq_right (by omega)
  have hq := h u ⟨i,by omega,by rwa [he i hi]⟩
  rw [reduce_size (show u (n+1) = 0 by simp [u])] at hq
  have eq : form m u u n n = form m p p n n := by
    refine sum_congr rfl fun i hi => ?_
    rw [he i (by have := mem_range.mp hi; omega)]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [he j (by have := mem_range.mp hj; omega)]
  rwa [eq] at hq

theorem on_monic (h : Fit m a n) (p : ℕ → ℝ) :
    form m p (P a n) n n = p n * D a n := by
  unfold form
  rw [sum_range_succ,← reflect_row m a (show 0+n = n by omega),(orthogonal h).1]
  have hz : (∑ i ∈ range n, p i * row m (P a n) n i) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [(orthogonal h).2 i (mem_range.mp hi),mul_zero]
  rw [hz,zero_add]

theorem monic_energy (h : Fit m a n) : form m (P a n) (P a n) n n = D a n := by
  rw [on_monic h,leading,one_mul]

theorem form_sub (m p q v : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    form m (fun i => p i - t * q i) v n n = form m p v n n - t * form m q v n n := by
  simp only [form,sub_mul,mul_assoc,sum_sub_distrib,mul_sum]

theorem residual (h : Fit m a (n+1)) (p : ℕ → ℝ) :
    let u := fun i => p i - p (n+1) * P a (n+1) i
    form m p p (n+1) (n+1) = form m u u n n + p (n+1)^2 * D a (n+1) := by
  intro u
  have hu : u (n+1) = 0 := by simp [u,leading]
  rw [← reduce_size hu,show u = fun i => p i - p (n+1) * P a (n+1) i from rfl,
    form_sub,swap m p u,form_sub,swap m (P a (n+1)) u,form_sub,
    swap m (P a (n+1)) p,on_monic h,monic_energy h]
  ring

theorem psd (h : Positive m n) (p : ℕ → ℝ) : 0 ≤ form m p p n n := by
  by_cases hp : ∃ i ≤ n, p i ≠ 0
  · exact (h p hp).le
  push Not at hp
  exact le_of_eq (sum_eq_zero (fun i hi => by
    rw [hp i (by have := mem_range.mp hi; omega),zero_mul])).symm

theorem positive_of_fit (h : Fit m a n) (ha : ∀ i < n, |a i| < 1) : Positive m n := by
  induction n with
  | zero =>
    rintro p ⟨i,hi,hp⟩
    have : i = 0 := by omega
    subst i
    simpa [form,row,lag,h.1,pow_two] using sq_pos_of_ne_zero hp
  | succ n ih =>
    have hm := ih (shorter h (Nat.le_succ n)) (fun i hi => ha i (by omega))
    rintro p ⟨i,hi,hp⟩
    by_cases he : p (n+1) = 0
    · rw [reduce_size he]
      exact hm p ⟨i,by by_contra! hh; exact hp ((congrArg p (show i = n+1 by omega)).trans he),hp⟩
    · rw [residual h]
      exact add_pos_of_nonneg_of_pos (psd hm _) (mul_pos (sq_pos_of_ne_zero he) (dpos ha))

end Echo
