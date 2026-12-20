import Stages

noncomputable section
namespace Wu
open Finset
open scoped Classical

variable {B : ℕ → ℕ} {x y n t i j : ℕ}

theorem countP_next (B : ℕ → ℕ) (x : ℕ) :
    countP B (x+1) = countP B x + if omitted B (x+1) then 0 else 1 := by
  have he : Icc 1 (x+1) = insert (x+1) (Icc 1 x) := by
    ext i; simp only [mem_Icc,mem_insert]; omega
  rw [countP, countP, he,filter_insert]
  split
  · rw [card_insert_of_notMem]
    simp
  · rename_i h
    rw [ite_eq_left (not_not.mp h),add_zero]

theorem target_exists (B : ℕ → ℕ) (hn : 0 < n) (hex : ∃ x, n ≤ countP B x) :
    ∃ y, Target B n y := by
  have hm : n ≤ countP B (Nat.find hex) := Nat.find_spec hex
  have hl := fun {x} (h : x < Nat.find hex) => Nat.find_min hex h
  generalize Nat.find hex = b at hm hl
  cases b with
  | zero => simp [countP] at hm; omega
  | succ b =>
    have hh := hl (Nat.lt_succ_self b)
    rw [countP_next] at hm
    have he : ¬ omitted B (b+1) := by
      intro h; rw [ite_eq_left h] at hm;omega
    rw [ite_eq_right he] at hm
    exact ⟨b+1,Nat.succ_pos _,he,by rw [countP_next,ite_eq_right he]; omega⟩

def available (B : ℕ → ℕ) := ∀ n, 1 ≤ n → ∃ y, Target B n y

theorem sparse_available (F : ℕ → ℕ) : available (sparse F) := by
  intro n hn
  apply target_exists _ hn
  refine ⟨sparse F n,?_⟩
  have he := count_sum (sparse F) (sparse F n)
  rw [omitted_index (sparse_valid F)] at he
  have := sparse_double F n
  omega

def witness (F : ℕ → ℕ) (i : ℕ) := sparse F (stop i) + 1 - stop i

theorem witness_large (F : ℕ → ℕ) (i : ℕ) : i+2 ≤ witness F i := by
  have := stop_big i
  have := sparse_double F (stop i)
  unfold witness
  omega

theorem witness_exact (F : ℕ → ℕ) (i : ℕ) : first (sparse F) (witness F i) (i+2) := by
  apply exact_window (s := i+2) (t := stop i) (sparse_valid F) (by omega) rfl
  · have := sparse_step F (stop i); omega
  exact sparse_end F i

theorem witness_increasing (F : ℕ → ℕ) : StrictMono (witness F) := by
  have hs : StrictMono (fun n => sparse F n + 1 - n) := by
    apply strictMono_nat_of_lt_succ
    intro n
    have := sparse_step F n
    have := sparse_double F n
    omega
  exact hs.comp stop_inc

/-- Arbitrary growth envelope, unbounded gaps tending to infinity,
and first hitting times in exact increasing order. -/
theorem universal (F : ℕ → ℕ) :
    ∃ B a : ℕ → ℕ, Valid B ∧ available B ∧
      (∀ i, 0 < i → F i ≤ B i) ∧
      (∀ c, ∃ N, ∀ i ≥ N, B i + c ≤ B (i+1)) ∧
      StrictMono a ∧ (∀ i, i+2 ≤ a i ∧ first B (a i) (i+2)) :=
  ⟨_,_,sparse_valid F,sparse_available F,fun _ => sparse_major F,sparse_gaps F,
    witness_increasing F,fun i => ⟨witness_large F i,witness_exact F i⟩⟩

/-- For positive k this says B(i) / i^(1+1/k) tends to infinity, after
taking k-th powers and testing against all natural thresholds. -/
def Faster (B : ℕ → ℕ) (k : ℕ) :=
  ∀ c : ℕ, ∃ N, ∀ i ≥ N, c * i^(k+1) < B i ^ k

theorem fast_cubic (hc : ∀ i, 0 < i → i^3 ≤ B i) {k : ℕ} (hk : 1 ≤ k) :
    Faster B k := by
  intro c
  refine ⟨c+1,fun i hi => ?_⟩
  calc
    c * i^(k+1) < i * i^(k+1) := Nat.mul_lt_mul_of_pos_right hi (Nat.pow_pos (by omega))
    _ = i^(k+1+1) := (pow_succ' _ _).symm
    _ ≤ i^(3*k) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (i^3)^k := pow_mul _ _ _
    _ ≤ B i^k := Nat.pow_le_pow_left (hc _ (by omega)) _

def bound (B : ℕ → ℕ) (k : ℕ) :=
  ∃ N, ∀ n ≥ N, 1 ≤ n → done B n (k+1)

/-- One witness simultaneously defeats every proposed exponent,
even when the conclusion is weakened to an eventual bound. -/
theorem refute :
    ∃ B : ℕ → ℕ, Valid B ∧ available B ∧
      (∀ c, ∃ N, ∀ i ≥ N, B i + c ≤ B (i+1)) ∧
      ∀ k : ℕ, 1 ≤ k → Faster B k ∧ ¬ bound B k := by
  obtain ⟨B,a,hv,ha,hc,hg,_,he⟩ := universal (fun i => i^3)
  refine ⟨B,hv,ha,hg,fun k hk => ⟨fast_cubic hc hk,?_⟩⟩
  rintro ⟨N,hN⟩
  obtain ⟨hl,hf⟩ := he (N+k)
  exact hf.2 (k+1) (by omega) (hN _ (by omega) (by omega))

end Wu
