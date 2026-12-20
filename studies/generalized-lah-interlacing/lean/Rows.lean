import Chains
noncomputable section
namespace Lah
open Polynomial Finset Filter
variable {n i j : ℕ} {u v w : ℕ → ℝ} {p q : ℝ[X]} {a b x y : ℝ}

variable {l : ℕ} {A : ℕ → ℕ → ℝ} {b₀ : ℕ → ℝ}

def row (A : ℕ → ℕ → ℝ) (b₀ : ℕ → ℝ) (l : ℕ) : ℕ → ℝ[X]
| 0 => 1
| m+1 => X * row A b₀ l m + C (b₀ m) * chain (A m) (row A b₀ l m) l

structure Parameters (A : ℕ → ℕ → ℝ) (b₀ : ℕ → ℝ) (l : ℕ) : Prop where
  many : 0 < l
  scale : ∀ m, 0 < b₀ m
  pos : ∀ m i, i < l → 0 < A m i
  inc : ∀ m i, i < l → A m i ≤ A (m+1) i

theorem chain_coeff (D : ℕ → ℝ) (p : ℝ[X]) (l k : ℕ) :
    (chain D p l).coeff k = (∏ i ∈ range l, (D i+k)) * p.coeff k := by
  induction l with
  | zero => simp [chain]
  | succ l ih => rw [chain,E_coeff,ih,prod_range_succ];ring

theorem row_coeff (A : ℕ → ℕ → ℝ) (b₀ : ℕ → ℝ) (l m k : ℕ) :
    (row A b₀ l (m+1)).coeff k =
      (if k = 0 then 0 else (row A b₀ l m).coeff (k-1)) +
      b₀ m * ((∏ i ∈ range l, (A m i+k)) * (row A b₀ l m).coeff k) := by
  rw [row,coeff_add,coeff_C_mul,chain_coeff]
  cases k <;> simp

theorem roots_one : Roots 0 1 (fun _ => 0) :=
  ⟨⟨by intros;omega,rfl⟩,1,by norm_num,by simp [factors]⟩

theorem Parameters.invariant (H : Parameters A b₀ l) (n : ℕ) :
    ∃ u v, Roots n (row A b₀ l n) u ∧
      Roots n (chain (A n) (row A b₀ l n) l) v ∧ Shifts n u v := by
  induction n with
  | zero =>
    obtain ⟨u,hu,_⟩ := chain_run roots_one (H.pos 0)
    exact ⟨_,_,roots_one,hu,by intro i hi;omega⟩
  | succ n ih =>
    obtain ⟨u,v,h,g,hs⟩ := ih
    obtain ⟨w,t,hw,ht,hst,_⟩ := propagation h g hs H.many (H.scale n) (H.pos n) (H.inc n)
    exact ⟨w,t,hw,ht,hst⟩

theorem interlacing (H : Parameters A b₀ l) (n : ℕ) :
    ∃ u w, Roots n (row A b₀ l n) u ∧ Roots (n+1) (row A b₀ l (n+1)) w ∧
      ∀ i < n, w i < u i ∧ u i < w (i+1) := by
  obtain ⟨u,v,h,g,hs⟩ := H.invariant n
  obtain ⟨w,t,hw,_,_,hst⟩ := propagation h g hs H.many (H.scale n) (H.pos n) (H.inc n)
  exact ⟨u,w,h,hw,hst⟩

end Lah
