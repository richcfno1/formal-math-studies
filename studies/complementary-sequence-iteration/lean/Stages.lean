import Window

noncomputable section
namespace Wu
open Finset
open scoped Classical

variable {B : ℕ → ℕ} {x y n t i j : ℕ}

/-- Last rank of block i, with within-block step i+2. -/
def stop (i : ℕ) := (i+2)^(i+1)

theorem stop_big (i : ℕ) : i+1 < stop i := Nat.lt_pow_self (by omega)

theorem stop_inc : StrictMono stop := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold stop
  exact (Nat.pow_lt_pow_left (a := i+2) (b := i+1+2) (n := i+1) (by omega) (by omega)).trans
    (Nat.pow_lt_pow_right (by omega) (by omega))

theorem stop_covers (n : ℕ) : ∃ i, n ≤ stop i := ⟨n,by have := stop_big n;omega⟩

def stage (n : ℕ) := Nat.find (stop_covers n)

theorem stage_le : stage n ≤ i ↔ n ≤ stop i := by
  have hn : n ≤ stop (stage n) := Nat.find_spec (stop_covers n)
  exact ⟨fun h => hn.trans (stop_inc.monotone h), fun h => Nat.find_min' (stop_covers n) h⟩

theorem stage_mono : Monotone stage :=
  fun _ _ h => stage_le.mpr (h.trans (stage_le.mp le_rfl))

theorem stop_last {r : ℕ} (hr : r ≤ (i+2)^i) :
    0 < stop i - r ∧ stage (stop i - r) = i := by
  have hp : 0 < (i+2)^i := Nat.pow_pos (by omega)
  have he : stop i = (i+2)*(i+2)^i := pow_succ' _ _
  have h : (i+2)^i ≤ stop i-r := by
    have := Nat.mul_le_mul_right ((i+2)^i) (show 2 ≤ i+2 by omega)
    omega
  refine ⟨hp.trans_le h,le_antisymm (stage_le.mpr (Nat.sub_le ..)) ?_⟩
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    by_contra hn
    have hc : stop (i+1)-r ≤ stop i := stage_le.mp (by omega)
    have hd : stop i < (i+1+2)^(i+1) :=
      Nat.pow_lt_pow_left (by omega) (by omega)
    omega

variable (F : ℕ → ℕ)

/-- The block offset dominates the entire prescribed prefix. -/
def base (F : ℕ → ℕ) (i : ℕ) := (range (stop i+1)).sup F

theorem base_mono : Monotone (base F) := by
  intro i j hij
  exact sup_mono (range_mono (Nat.succ_le_succ (stop_inc.monotone hij)))

def sparse (F : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else base F (stage n) + (stage n + 2)*n

theorem sparse_pos (hn : 0 < n) :
    sparse F n = base F (stage n) + (stage n + 2)*n :=
  ite_eq_right hn.ne'

theorem sparse_major (hn : 0 < n) : F n ≤ sparse F n := by
  rw [sparse_pos F hn]
  apply le_add_right
  exact le_sup (mem_range.mpr (Nat.lt_succ_of_le (stage_le.mp le_rfl)))

theorem sparse_step (n : ℕ) : sparse F n + (stage n+2) ≤ sparse F (n+1) := by
  have hh := stage_mono (Nat.le_succ n)
  have hb := base_mono F hh
  have hm := Nat.mul_le_mul_right n (Nat.add_le_add_right hh 2)
  rw [sparse_pos F (Nat.succ_pos n),Nat.mul_succ]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp only [show sparse F 0 = 0 by rfl, mul_zero, zero_add]; omega
  · rw [sparse_pos F hn]
    omega

theorem sparse_double (n : ℕ) : 2*n ≤ sparse F n := by
  induction n with
  | zero => simp
  | succ n ih => have := sparse_step F n; omega

theorem sparse_valid : Valid (sparse F) := by
  refine ⟨by simp [sparse],strictMono_nat_of_lt_succ fun n => ?_⟩
  have := sparse_step F n
  omega

theorem sparse_gaps (a : ℕ) : ∃ N, ∀ n ≥ N, sparse F n + a ≤ sparse F (n+1) := by
  refine ⟨stop a+1,fun n hn => ?_⟩
  have hg : ¬ stage n ≤ a := fun he => (stage_le.mp he).not_gt hn
  have := sparse_step F n
  omega

theorem sparse_end (i : ℕ) (r : ℕ) (hr : r ≤ (i+2)^i) :
    sparse F (stop i-r) + (i+2)*r = sparse F (stop i) := by
  obtain ⟨hp,he⟩ := stop_last hr
  have h : stage (stop i) = i := by simpa using (stop_last (i := i) (r := 0) (by omega)).2
  rw [sparse_pos F hp, sparse_pos F (show 0 < stop i by omega),he,h,add_assoc,← mul_add,
    Nat.sub_add_cancel (by omega)]

end Wu
