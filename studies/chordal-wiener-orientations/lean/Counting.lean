import Shortcuts

namespace Wiener
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G D : Rel V} {z : V} {n M : ℕ} {p : ℕ → V}

theorem Frame.few_dirty (c : Frame D z M p) (s : Strong D) (g : LocalBase G z)
    (o : Orientation G D) (size : Fintype.card V = n+1)
    (huge : 10^20 ≤ n) (many : 10000*(n-M) ≤ n)
    (budget : (∑ u, gain D z u) ≤ 4*(n:ℤ)^2) :
    800*(dirty G D z p M n).card ≤ n := by
  let high := (Icc (n/10000+1) M).image p
  let rich := univ.filter fun u => 500000*(n:ℤ) ≤ gain D z u
  have count : high.card = M+1-(n/10000+1) := by
    unfold high
    rw [card_image_iff.mpr (fun i hi j hj => c.inj (mem_Icc.mp hi).2 (mem_Icc.mp hj).2),
      Nat.card_Icc]
  have outside : (univ \ high).card = n+1-high.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,size]
  have rare : 125000*rich.card ≤ n := by
    have e : ∑ _u ∈ rich, 500000*(n:ℤ) ≤ 4*(n:ℤ)^2 := by
      apply le_trans _ budget
      apply le_trans _ (sum_le_univ_sum_of_nonneg (s:=rich) (gain_nonneg (g.hub o) s))
      exact sum_le_sum fun u hu => (mem_filter.mp hu).2
    rw [sum_const,nsmul_eq_mul] at e
    have f : (125000:ℤ)*rich.card*(n:ℤ) ≤ (n:ℤ)*n := by nlinarith only [e]
    have le := le_of_mul_le_mul_right f (show 0 < (n:ℤ) by omega)
    omega
  have sub : univ \ goodSet D z p M n ⊆ (univ \ high) ∪ rich := by
    intro x hx
    by_cases a : x ∈ high
    · apply mem_union_right
      apply mem_filter.mpr
      refine ⟨mem_univ _,le_of_not_gt fun h => ?_⟩
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨a,h⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,a⟩)
  have bad := (card_le_card sub).trans (card_union_le _ _)
  have bound (u : V) (_ : u ∈ univ \ goodSet D z p M n) : (closed G z u).card ≤ 5 := by
    unfold closed
    split
    · simp
    · rename_i e
      exact (card_insert_le _ _).trans (Nat.succ_le_succ (g.four u e))
  have lim := card_biUnion_le_card_mul _ _ 5 bound
  unfold dirty
  omega

def starts (G D : Rel V) (z : V) (p : ℕ → V) (M n : ℕ) : Finset ℕ :=
  Icc (n/2) (M-100) \ (dirty G D z p M n).biUnion (fun u => Icc (h D z u - 99) (h D z u))

theorem many_starts (huge : 10^20 ≤ n) (many : 10000*(n-M) ≤ n)
    (few : 800*(dirty G D z p M n).card ≤ n) :
    n ≤ 4*(starts G D z p M n).card := by
  let X := dirty G D z p M n
  let f := fun u => Icc (h D z u - 99) (h D z u)
  have bd := card_biUnion_le_card_mul X f 100 (by
    intro u _
    unfold f
    rw [Nat.card_Icc]
    omega)
  have le : (Icc (n/2) (M-100)).card ≤ (starts G D z p M n).card + (X.biUnion f).card :=
    card_le_card_sdiff_add_card
  rw [Nat.card_Icc] at le
  change 800*X.card ≤ n at few
  omega

theorem Frame.start_gain (c : Frame D z M p) (s : Strong D) (g : LocalBase G z)
    (o : Orientation G D) (huge : 10^20 ≤ n) (i : ℕ) (hi : i ∈ starts G D z p M n) :
    25*(n:ℤ) ≤ gain D z (p i) := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
  rw [mem_Icc] at h1
  have travel (j : ℕ) (lo : i ≤ j) (up : j ≤ i+100) :
      dist D (p i) (p j) ≤ (j-i)*10^10 := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : i = j+1
      · simp [e,dist_self]
      have clean : p j ∉ dirty G D z p M n := by
        intro bad
        apply h2
        apply mem_biUnion.mpr
        refine ⟨p j,bad,?_⟩
        rw [c.level j (by omega),mem_Icc]
        omega
      have prev := ih (by omega) (by omega)
      have step := c.up s g o huge j (by omega) (by omega) clean
      have tri := s.tri (p i) (p j) (p (j+1))
      omega
  have close : ∀ j ∈ Icc (i+1) (i+100), dist D (p i) (p j) ≤ 10^12 := by
    intro j hj
    rw [mem_Icc] at hj
    have d := travel j (by omega) hj.2
    omega
  have row := c.row_segment s (g.hub o) i _ _ _ (by omega) (by omega) (by omega) (by omega) close
  rw [show ((i+100:ℕ):ℤ)+1-((i+1:ℕ):ℤ) = 100 by omega] at row
  omega

theorem Frame.impossible (c : Frame D z M p) (s : Strong D) (g : LocalBase G z)
    (o : Orientation G D) (size : Fintype.card V = n+1)
    (huge : 10^20 ≤ n) (large : (n:ℤ)^3 - 3*(n:ℤ)^2 ≤ 3*W D) : False := by
  obtain ⟨many,budget⟩ := c.density s (g.hub o) size huge large
  have few := c.few_dirty s g o size huge many budget
  have nstarts := many_starts huge many few
  let I := starts G D z p M n
  have small (i : ℕ) (hi : i ∈ I) : i ≤ M :=
    le_trans (mem_Icc.mp (mem_sdiff.mp hi).1).2 (Nat.sub_le _ _)
  have tot : ∑ _i ∈ I, 25*(n:ℤ) ≤ 4*(n:ℤ)^2 := by
    apply le_trans _ budget
    exact sum_injected (p:=p) (gain_nonneg (g.hub o) s)
      (fun i hi j hj => c.inj (small i hi) (small j hj)) (c.start_gain s g o huge)
  rw [sum_const,nsmul_eq_mul] at tot
  have le : (n:ℤ) ≤ 4*(I.card:ℤ) := by exact_mod_cast nstarts
  have pos : 0 < (n:ℤ) := by omega
  nlinarith only [tot,mul_le_mul_of_nonneg_right le pos.le,mul_pos pos pos]

theorem strict_upper (g : LocalBase G z) (o : Orientation G D) (s : Strong D)
    (size : Fintype.card V = n+1) (huge : 10^20 ≤ n) :
    3*W D < (n:ℤ)^3 - 3*(n:ℤ)^2 := by
  by_contra! bad
  rcases exists_frame s (g.hub o) with ⟨M,p,c⟩ | ⟨M,p,c⟩
  · exact c.impossible s g o size huge bad
  · exact c.impossible s.reverse g o.reverse size huge (by rw [s.rev_W];exact bad)

end
end Wiener
