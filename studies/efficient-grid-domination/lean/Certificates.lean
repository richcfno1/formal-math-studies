import Orientation

namespace Grid

variable {n : ℕ}

def different (n u v : ℕ) : Bool :=
  (List.range 8).all fun d => (List.range n).any fun t =>
    hit n u 0 t != hit n v (row n d t) (col n d t)

def certify (n : ℕ) (s : List ℕ) :=
  (List.range s.length).all fun i =>
    valid n (s.getD i 0) && (List.range s.length).all fun j =>
      (i==j) || different n (s.getD i 0) (s.getD j 0)

theorem lower_of_certify (hn : 2 ≤ n) {s : List ℕ} (h : certify n s) :
    s.length ≤ count n := by
  have H (i : Fin s.length) := Bool.and_eq_true _ _ |>.mp
    (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))
  let S (i : Fin s.length) : Solution n := ⟨_,verified (H i).1⟩
  let π (i : Fin s.length) := Quotient.mk (classes n) (S i)
  have inj : Function.Injective π := by
    intro i j he
    by_contra ne
    have neq : i.val ≠ j.val := fun c => ne (Fin.ext c)
    have k := List.all_eq_true.mp (H i).2 j.val (List.mem_range.mpr j.isLt)
    have m : different n (s.getD i.val 0) (s.getD j.val 0) := by simpa [neq] using k
    obtain ⟨f,p⟩ := (show Same (S i) (S j) from Quotient.exact he)
    obtain ⟨d,q,w⟩ := side hn f
    obtain ⟨t,ht,z⟩ := List.any_eq_true.mp (List.all_eq_true.mp m d (List.mem_range.mpr q))
    let a : Fin n := ⟨t,List.mem_range.mp ht⟩
    have A := p (firstRow a)
    change hit n (s.getD i.val 0) 0 t = true ↔
      hit n (s.getD j.val 0) (X (f.val (firstRow a))) (Y (f.val (firstRow a))) = true at A
    unfold X Y at A
    rw [(w a).1,(w a).2] at A
    simp only [bne_iff_ne] at z
    exact z (Bool.eq_iff_iff.mpr A)
  simpa [count] using Nat.card_le_card_of_injective π inj

end Grid
