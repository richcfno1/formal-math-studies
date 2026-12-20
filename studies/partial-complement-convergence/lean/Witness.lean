import Prefix

noncomputable section
namespace Dispersion
open Finset


variable {d : Seq} {a b c i j x y : ℕ}

def form (a b c : ℕ) : Seq := fun i =>
  if i = 0 then a else if i = 1 then b else if i = 2 then c else i

def W (a b c : ℕ) := integrate (form a b c)

theorem eventual_tail (u : ∀ i ≥ 3, d i = i) : R (integrate d) := by
  have m : StrictMono (integrate d) := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [integrate,integrate,area_succ]
    omega
  refine ⟨by simp [integrate,area],m,Set.infinite_of_forall_exists_gt ?_⟩
  intro n
  let i := n+3
  have v : n < d i := by rw [u _ (by unfold i; omega)]; unfold i; omega
  refine ⟨integrate d (i+1)-1,⟨?_,?_⟩,?_⟩
  · rw [integrate]; omega
  · rintro ⟨k,h⟩
    have g : 0 < integrate d (i+1) := by rw [integrate]; omega
    have t : k < i+1 := m.lt_iff_lt.mp (by omega)
    have w := m.monotone (show k ≤ i by omega)
    rw [h,integrate,integrate,area_succ] at w
    omega
  rw [integrate,area_succ]
  omega


theorem witness (a b c : ℕ) : R (W a b c) :=
  eventual_tail (fun i hi => by simp [form,show i ≠ 0 by omega,
    show i ≠ 1 by omega,show i ≠ 2 by omega])

theorem bracket {e : Seq} (h : Step d e) (i j : ℕ)
    (u : area d i ≤ j + area e j) (v : j + area e j < area d (i+1)) : e j = i := by
  have w := h i j
  by_cases z : i = 0
  · omega
  have t := h (i-1) j
  rw [Nat.sub_add_cancel (by omega)] at t
  omega

theorem trial (a b c x y : ℕ)
    (h : area (form a b c) x = 0) (u : 0 < area (form a b c) (x+1))
    (w : area (form a b c) y ≤ 1+x) (v : 1+x < area (form a b c) (y+1)) :
    T (W a b c) 1 = x+2 ∧ T (W a b c) 2 = x+y+3 := by
  have f := witness a b c
  have g := f.crossing
  unfold W at g
  rw [gap_integral] at g
  have s : gap (T (W a b c)) 0 = x := bracket g x 0 h.le u
  have t : gap (T (W a b c)) 1 = y := by
    apply bracket (show Step (form a b c) (gap (T (W a b c))) from g) y 1
    · rw [show area (gap (T (W a b c))) 1=x by simpa [area] using s]
      exact w
    rw [show area (gap (T (W a b c))) 1=x by simpa [area] using s]
    exact v
  have q := f.transpose.total 1
  have r := f.transpose.total 2
  rw [show (2:ℕ)=1+1 by rfl,area_succ,t] at r
  simp [area,s] at q r
  omega

theorem ref_one : rank 1 0 = 1 ∧ rank 1 1 = 3 ∧ rank 1 2 = 6 ∧
    T (rank 1) 0 = 1 ∧ T (rank 1) 1 = 2 ∧ T (rank 1) 2 = 4 := by
  rw [rank_T one_pos]
  norm_num [rank,integrate,down,up,leftRank,area,Finset.sum_range_succ]

theorem ref_half : rank (1/2) 0 = 1 ∧ rank (1/2) 1 = 2 ∧ rank (1/2) 2 = 4 ∧
    T (rank (1/2)) 2 = 7 := by
  rw [rank_T (by norm_num)]
  have h : ⌊(1/2:ℝ)⌋₊ = 0 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  norm_num [rank,integrate,down,up,leftRank,area,Finset.sum_range_succ,h]

end Dispersion
