import Expansion
open Finset
namespace EulerGamma
noncomputable section

abbrev Form := ℝ → ℝ → ℝ
abbrev Vector := ℕ → ℝ
def evaluate (n : ℕ) (c : Vector) (u v : ℝ) : ℝ :=
  ∑ i ∈ range (n+1), c i * u^(n-i) * v^i

def rev (n : ℕ) (c : Vector) : Vector := fun i => c (n-i)

theorem reverse_eval (n : ℕ) (c : Vector) (u v : ℝ) :
    evaluate n (rev n c) u v = evaluate n c v u := by
  unfold evaluate rev
  rw [← sum_range_reflect (fun i => c i * v^(n-i) * u^i) (n+1)]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.add_sub_cancel,Nat.sub_sub_self h]
  ring

def Hom (n : ℕ) (f : Form) := ∃ c : Vector, ∀ u v, evaluate n c u v = f u v
variable {n : ℕ} {f g : Form}

theorem blank (n : ℕ) : Hom n (fun _ _ => 0) := ⟨fun _ => 0,by simp [evaluate]⟩

theorem Hom.scale (h : Hom n f) (a : ℝ) : Hom n (fun u v => a * f u v) := by
  obtain ⟨c,hc⟩ := h
  use fun i => a*c i
  intro u v
  dsimp only
  rw [← hc]
  simp only [evaluate,mul_sum,mul_assoc]

theorem Hom.add (h : Hom n f) (h' : Hom n g) : Hom n (fun u v => f u v + g u v) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := h'
  use fun i => c i+d i
  intro u v
  dsimp only
  rw [← hc,← hd]
  simp only [evaluate,add_mul,sum_add_distrib]

theorem Hom.swap (h : Hom n f) : Hom n (fun u v => f v u) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨rev n c,fun u v => (reverse_eval n c u v).trans (hc v u)⟩

theorem Hom.left (h : Hom n f) : Hom (n+1) (fun u v => u*f u v) := by
  obtain ⟨c,hc⟩ := h
  use fun i => if i ≤ n then c i else 0
  intro u v
  dsimp only
  rw [← hc,evaluate,sum_range_succ]
  simp only [Nat.not_succ_le_self,↓reduceIte,zero_mul,add_zero,evaluate,mul_sum]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [ite_eq_left h,show n+1-i=n-i+1 by omega,pow_succ]
  ring

theorem Hom.right (h : Hom n f) : Hom (n+1) (fun u v => v*f u v) := h.swap.left.swap

theorem Hom.raise (h : Hom n f) (d : ℕ) : Hom (n+d) (fun u v => v^d*f u v) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    simp only [pow_succ',mul_assoc]
    exact ih.right

theorem Hom.both (h : Hom n f) (d : ℕ) : Hom (n+2*d) (fun u v => (u*v)^d*f u v) := by
  rw [show n+2*d = n+d+d by omega]
  simp only [mul_pow,mul_assoc]
  exact (h.raise d).swap.raise d |>.swap

theorem simple (n : ℕ) : Hom n (fun u v => (u+v)^n) := by
  induction n with
  | zero => exact ⟨fun _ => 1,by simp [evaluate]⟩
  | succ n ih =>
    simp only [pow_succ' _ n,add_mul]
    exact ih.left.add ih.right

theorem combine {ι : Type} (s : Finset ι) (a : ι → Form) (ha : ∀ i ∈ s, Hom n (a i)) :
    Hom n (fun u v => ∑ i ∈ s, a i u v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using blank n
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (ha i (mem_insert_self _ _)).add (ih fun j hj => ha j (mem_insert_of_mem hj))

end
end EulerGamma
