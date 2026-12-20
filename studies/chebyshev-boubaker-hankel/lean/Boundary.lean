import Band
import Transfer
namespace Boubaker
noncomputable section
open Finset
variable {R : Type*} [CommRing R]
variable (r s : R)

def wave (r : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n+2 => -r*wave r (n+1)-wave r n

def sol (u v : R) : ℕ → R
  | 0 => u
  | 1 => v
  | i+2 => wave r i*(r*u+(s-1)*v)-sol u v i

theorem solFour (u v : R) (i : ℕ) :
    sol r s u v i+r*sol r s u v (i+1)+2*sol r s u v (i+2)+r*sol r s u v (i+3)
      +sol r s u v (i+4)=0 := by
  simp only [sol,wave]
  ring

theorem pick (a : R) (x : ℕ → R) {i n : ℕ} (h : i<n) :
    ∑ j ∈ range n, delta i j a*x j=a*x i := by
  simp [delta,ite_mul,h]

theorem solves (u v : R) : Solves (T r s) (sol r s u v) := by
  intro n i h
  match i with
  | 0 =>
    simp only [T,add_mul,sum_add_distrib,pick _ _ (show 0<n+2 by omega),
      pick _ _ (show 2<n+2 by omega)]
    simp [sol,wave]
  | 1 =>
    simp only [T,add_mul,sum_add_distrib,pick _ _ (show 1<n+2 by omega),
      pick _ _ (show 2<n+2 by omega),pick _ _ (show 3<n+2 by omega)]
    simp [sol,wave];ring
  | i+2 =>
    simp only [T,add_mul,sum_add_distrib,pick _ _ (show i<n+2 by omega),
      pick _ _ (show i+1<n+2 by omega),pick _ _ (show i+2<n+2 by omega),
      pick _ _ (show i+3<n+2 by omega),pick _ _ (show i+4<n+2 by omega),one_mul]
    exact solFour r s u v i

theorem above (i j : ℕ) (h : i<j) : T r s i (j+2)=0 := by
  match i with
  | 0 | 1 | _+2 =>
    simp only [T,delta]
    split_ifs <;> first | contradiction | omega | ring

theorem tip (i : ℕ) : T r s i (i+2)=1 := by
  match i with
  | 0 | 1 => simp [T,delta]
  | j+2 => simp [T,delta,show j+2+2≠j by omega]

def d := wedge (sol r s 1 0) (sol r s 0 1)

theorem determinant (n : ℕ) : (H (D r s) n).det = d r s n := by
  rw [reduce]
  exact transfer n (solves r s 1 0) (solves r s 0 1) rfl rfl rfl (above r s) (tip r s)

end
end Boubaker
