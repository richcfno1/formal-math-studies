import Vanishing

open Finset
namespace Clusteron
noncomputable section

def posTail (n : ℕ) (y : ℤ) (d r : ℕ) :=
  ∑ j ∈ Ico 1 d, atom n (y+j) r

def negTail (n : ℕ) (y : ℤ) (d r : ℕ) :=
  ∑ j ∈ range (n+1-d), atom n (y-n+j+d) r

theorem join_tails (n : ℕ) (y : ℤ) {d : ℕ} (hd : d ∈ Ico 1 n) (r : ℕ) :
    ∑ j ∈ range n, atom n (y-n+j+d) r =
      negTail n y d r + posTail n y d r := by
  rw [mem_Ico] at hd
  rw [negTail,posTail,show range n = range ((n+1-d)+(d-1)) by congr 1;omega,
    sum_range_add,sum_Ico_eq_sum_range]
  congr 1
  exact sum_congr rfl fun i _ => by congr 1;omega

theorem tail_diff (n : ℕ) (y : ℤ) {d : ℕ} (hd : d ∈ Ico 1 n) (r : ℕ) :
    posTail n y d r - posTail n (y+1) d r = atom n (y+1) r - atom n (y+d) r := by
  rw [mem_Ico] at hd
  rw [posTail,posTail,← sum_sub_distrib]
  have H := sum_Ico_sub (fun k : ℕ => -atom n (y+k) r) hd.1
  calc
    _ = ∑ k ∈ Ico 1 d, (-atom n (y+↑(k+1)) r - -atom n (y+k) r) := by
      refine sum_congr rfl fun i _ => ?_
      rw [show y+↑(i+1) = y+1+i by omega]
      ring
    _ = _ := by rw [H,Nat.cast_one];ring

theorem tiny_mix {y : ℤ} {S : ℤ → Prop} (n : ℕ) (F : ℕ → ℕ → K)
    (H : ∀ d ∈ Ico 1 n, ∀ r ∈ Ico 1 n, Tiny y S (lin y^(n-1) * F d r)) :
    Tiny y S (lin y^(n-1) * ((n-1:ℕ):K) * mix scalar n flat F) := by
  rw [mix,mul_sum]
  apply tiny_finset
  intro r hr
  rw [mul_sum]
  apply tiny_finset
  intro d hd
  have h := tiny_scale ((n-1:ℕ):ℚ) (tiny_scale (law n flat d r) (H d hd r hr))
  rw [map_natCast] at h
  convert h using 1
  ring

theorem tiny_pos (n : ℕ) (y : ℤ) :
    Tiny y (fun k => 0 < k) (lin y^(n-1) * ((n-1:ℕ):K) *
      mix scalar n flat (posTail n y)) := by
  apply tiny_mix
  intro d _ r hr
  rw [posTail,mul_sum]
  apply tiny_finset
  intro j hj
  rw [mem_Ico] at hj
  exact atom_pos hr _ (by omega)

theorem tiny_negTail (n : ℕ) (y : ℤ) :
    Tiny y (fun k => k < 0) (lin y^(n-1) * ((n-1:ℕ):K) *
      mix scalar n flat (negTail n y)) := by
  apply tiny_mix
  intro d _ r hr
  rw [negTail,mul_sum]
  apply tiny_finset
  intro j hj
  rw [mem_range] at hj
  rw [show y-(n:ℤ)+j+d = y+(-(n:ℤ)+j+d) by omega]
  exact atom_neg hr _ (by omega)

end
end Clusteron
