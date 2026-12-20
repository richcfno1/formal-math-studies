import Weight

noncomputable section
namespace ExtendedBell
open Finset


def missing (K : Params) (n : ℕ) := (K.map (fun a => box a n)).prod

def universal (w n : ℕ) := box (w+1) n

def corrected (K : Params) (n : ℕ) : ℚ := universal K.sum n * B K n

variable {K L : Params} {n : ℕ}

theorem missing_cons (a : ℕ) (K : Params) (n : ℕ) :
    missing (a ::ₘ K) n = box a n * missing K n := by simp [missing]

theorem completed (K : Params) : Factorial (fun n => Q K n * missing K n) := by
  induction K using Multiset.induction_on with
  | empty => intro a b; simp [Q_empty,missing]
  | cons a K ih =>
    have t : (fun n => Q (a ::ₘ K) n * missing (a ::ₘ K) n) =
        fun n => box (a+1) n * (Q K n * missing K n) := by
      funext n
      rw [Q_cons,missing_cons,box_succ]
      ring
    rw [t]
    exact (Factorial.box _).combine ih

theorem cleared (K : Params) : Whole (fun n => missing K n * B K n) :=
  weighted K (completed K)

theorem divides_box (K : Params) (n : ℕ) : missing K n ∣ box K.sum n := by
  induction K using Multiset.induction_on with
  | empty => simp [missing]
  | cons a K ih =>
    rw [missing_cons,Multiset.sum_cons]
    exact (Nat.mul_dvd_mul (dvd_refl _) ih).trans (boxed_left _ _ _)

theorem uniform {w : ℕ} (h : K.sum ≤ w) : Whole (fun n => box w n * B K n) := by
  intro n
  have t : missing K n ∣ box w n := by
    apply (divides_box K n).trans
    rw [← Nat.add_sub_of_le h]
    exact (dvd_mul_right _ _).trans (boxed_left _ _ _)
  obtain ⟨m,e⟩ := t
  dsimp only
  rw [e,Nat.cast_mul,mul_comm _ (m:ℚ),mul_assoc]
  exact (IntegerAt.nat m).mul (cleared K n)

theorem corrected_integral (K : Params) : Whole (corrected K) := uniform (Nat.le_succ _)

theorem corrected_first (K : Params) : corrected K 1 = ((K.sum+1).factorial:ℚ) := by
  rw [corrected,universal,box_one,first,mul_one]

theorem corrected_distinct : Function.Injective corrected := by
  intro K L e
  have h := congrFun e 1
  rw [corrected_first,corrected_first] at h
  have t : (K.sum+1).factorial = (L.sum+1).factorial := by exact_mod_cast h
  have a : K.sum = L.sum := by
    by_contra! w
    rcases w.lt_or_gt with w|w
    · exact ((Nat.factorial_lt (Nat.succ_pos K.sum)).mpr (Nat.succ_lt_succ w)).ne t
    exact ((Nat.factorial_lt (Nat.succ_pos L.sum)).mpr (Nat.succ_lt_succ w)).ne t.symm
  apply distinct
  funext n
  have q := congrFun e n
  rw [corrected,corrected,a] at q
  have v : 0 < universal L.sum n := box_pos _ _
  exact mul_left_cancel₀ (by positivity) q

def Adaptable : Prop := ∃ S : ℕ → ℕ → ℕ, (∀ w n, 0 < S w n) ∧
    (∀ K : Params, Whole (fun n => S K.sum n * B K n)) ∧
    Function.Injective (fun K : Params => fun n => (S K.sum n:ℚ) * B K n)

theorem adaptation : Adaptable :=
  ⟨universal,fun _ _ => box_pos _ _,corrected_integral,corrected_distinct⟩

end ExtendedBell
