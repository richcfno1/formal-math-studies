import Journal

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Zagreb
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable [DecidableEq V] [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

theorem path2_ne {x y z : V} (h : G.IsTree) (a : G.Adj x y) (b : G.Adj y z)
    (c : x ≠ z) : ¬ G.Adj x z := by
  intro e
  let p : G.Path x z := ⟨.cons a (.cons b .nil), by
    simp [Walk.isPath_def, a.ne, b.ne, c]⟩
  let q : G.Path x z := ⟨.cons e .nil, by simp [Walk.isPath_def, c]⟩
  have eq := congrArg (fun r : G.Path x z => r.val.length)
    ((h.isAcyclic.subsingleton_path x z).allEq p q)
  simp [p, q] at eq

theorem path2_unique {x y y' z : V} (h : G.IsTree) (a : G.Adj x y) (b : G.Adj y z)
    (a' : G.Adj x y') (b' : G.Adj y' z) (c : x ≠ z) : y = y' := by
  let p : G.Path x z := ⟨.cons a (.cons b .nil), by
    simp [Walk.isPath_def, a.ne, b.ne, c]⟩
  let q : G.Path x z := ⟨.cons a' (.cons b' .nil), by
    simp [Walk.isPath_def, a'.ne, b'.ne, c]⟩
  have eq := congrArg (fun r : G.Path x z => r.val.support)
    ((h.isAcyclic.subsingleton_path x z).allEq p q)
  simpa [p, q] using eq

theorem path3_unique {x y z y' z' w : V} (h : G.IsTree) (a : G.Adj x y) (b : G.Adj y z)
    (c : G.Adj z w) (a' : G.Adj x y') (b' : G.Adj y' z') (c' : G.Adj z' w)
    (d : x ≠ w) (e : ¬ G.Adj x w) : y = y' ∧ z = z' := by
  have xz : x ≠ z := fun t => e (t.symm ▸ c)
  have yw : y ≠ w := fun t => e (t ▸ a)
  have xz' : x ≠ z' := fun t => e (t.symm ▸ c')
  have yw' : y' ≠ w := fun t => e (t ▸ a')
  let p : G.Path x w := ⟨.cons a (.cons b (.cons c .nil)), by
    simp [Walk.isPath_def, a.ne, b.ne, c.ne, d, xz, yw]⟩
  let q : G.Path x w := ⟨.cons a' (.cons b' (.cons c' .nil)), by
    simp [Walk.isPath_def, a'.ne, b'.ne, c'.ne, d, xz', yw']⟩
  have eq := congrArg (fun r : G.Path x w => r.val.support)
    ((h.isAcyclic.subsingleton_path x w).allEq p q)
  simpa [p, q] using eq

theorem conn_sum (h : G.IsTree) (x : V) :
    conn G x = ∑ y ∈ G.neighborFinset x, excess G y := by
  have step (y : V) (a : y ∈ G.neighborFinset x) :
      excess G y = ∑ z, if x ≠ z ∧ G.Adj y z then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    have eq : ({z | x ≠ z ∧ G.Adj y z} : Finset V) = (G.neighborFinset y).erase x := by
      ext z
      simp [ne_comm]
    rw [eq, card_erase_of_mem ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp a).symm),
      card_neighborFinset_eq_degree]
    rfl
  rw [sum_congr rfl step, sum_comm, conn, card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro z _
  split_ifs with hcond
  · obtain ⟨ne, _, y, a, b⟩ := hcond
    rw [sum_eq_single_of_mem y ((G.mem_neighborFinset _ _).mpr a)]
    · simp [ne, b]
    intro t ht nt
    exact ite_eq_right (fun hn => nt (path2_unique h ((G.mem_neighborFinset _ _).mp ht) hn.2 a b ne))
  · symm
    apply sum_eq_zero
    intro y hy
    have a := (G.mem_neighborFinset _ _).mp hy
    exact ite_eq_right (fun hn => hcond ⟨hn.1, path2_ne h a hn.2 hn.1, y, a, hn.2⟩)
end Zagreb
