import Bits
open Finset
namespace GraphBell
noncomputable section
abbrev Test := Bool → Bool → Bool → ℝ

def T (W : Test) : Test := fun a b c =>
  W true a b + (wt a + wt b + wt c) * W false a b

def evalAt (W : Test) {n : ℕ} (f : Leader n 3) :=
  W (bit f 0) (bit f 1) (bit f 2)

def total (n : ℕ) (W : Test) := ∑ f : Leader n 3, evalAt W f

theorem childSum (W : Test) {n : ℕ} (f : Leader n 3) :
    ∑ o : Option (Slot f), evalAt W (put f o) = evalAt (T W) f := by
  rw [Fintype.sum_option]
  simp [evalAt, show (2:ℕ) = 1 + 1 from rfl, nextBit, T, nsmul_eq_mul, three]

theorem transfer (n : ℕ) (W : Test) : total (n+1) W = total n (T W) := by
  unfold total
  rw [← Equiv.sum_comp (addVertex n 3) (evalAt W), Fintype.sum_sigma]
  exact sum_congr rfl fun f _ => childSum W f

def a (n : ℕ) : ℝ := bell 3 n

theorem actual (n : ℕ) : a n = total n (fun _ _ _ => 1) := by
  unfold a bell
  rw [Fintype.card_congr (encoding n 3)]
  simp [total,evalAt]

theorem start (W : Test) : total 0 W = W false false false := by
  let x : Leader 0 3 := ⟨id,fun i => Fin.elim0 i⟩
  have h : (univ : Finset (Leader 0 3)) = {x} := by
    ext y
    exact iff_of_true (mem_univ y) (mem_singleton.mpr (Subtype.ext (funext fun i => Fin.elim0 i)))
  unfold total
  rw [h,sum_singleton]
  simp [evalAt,bit]

end
end GraphBell
