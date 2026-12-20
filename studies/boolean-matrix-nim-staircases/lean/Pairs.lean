import Defense

namespace MatrixNim
open Finset
noncomputable section
open scoped Classical

variable {V : Type} [DecidableEq V] {s t : Finset V} {E : V → V → Prop} {p : V → V} {x y : V}

variable {F : V → Prop} {side : V → Bool}

def Balance (s : Finset V) (F : V → Prop) : Prop :=
  s.card % 2 = 0 ∧ s.card ≤ 2 * (s.filter F).card

theorem two_less (a : x ∈ s) (b : y ∈ s) (c : y ≠ x) :
    ((s.erase x).erase y).card + 2 = s.card := by
  have e := mem_erase.mpr ⟨c,b⟩
  have f := card_erase_of_mem a
  have g := card_erase_of_mem e
  have := card_pos.mpr (show (s.erase x).Nonempty from ⟨_,e⟩)
  omega

theorem Match.even {s : Finset V} (f : Match side s p) : s.card % 2 = 0 := by
  by_cases h : s.Nonempty
  · obtain ⟨x,a⟩ := h
    have q := two_less a (f.mem a) (f.diff a)
    have e := Match.even (f.drop a)
    unfold dropPair at e
    omega
  have := card_pos.not.mpr h
  omega
termination_by s.card
decreasing_by exact drop_lt _ a

theorem Match.balance (f : Match side s p) (good : ∀ x ∈ s, F x ∨ F (p x)) :
    Balance s F := by
  have le : (s.filter (fun x => ¬F x)).card ≤ (s.filter F).card := by
    apply card_le_card_of_injOn p
    · intro x v
      obtain ⟨a,h⟩ := mem_filter.mp v
      exact mem_filter.mpr ⟨f.mem a, (good x a).resolve_left h⟩
    · intro x a y b e
      exact (f.inv (mem_filter.mp a).1).symm.trans
        ((congrArg p e).trans (f.inv (mem_filter.mp b).1))
  have := card_filter_add_card_filter_not (s := s) F
  exact ⟨f.even, by omega⟩

theorem Balance.choose_pair (f : Balance s F) (h : s.Nonempty) :
    ∃ x ∈ s, ∃ y ∈ s, y ≠ x ∧ F x ∧ Balance ((s.erase x).erase y) F := by
  obtain ⟨ev,le⟩ := f
  have pos := card_pos.mpr h
  obtain ⟨x,a⟩ := card_pos.mp (show 0 < (s.filter F).card by omega)
  obtain ⟨b,good⟩ := mem_filter.mp a
  by_cases all : ∀ y ∈ s, F y
  · obtain ⟨y,c,ne⟩ := exists_mem_ne (show 1 < s.card by omega) x
    have d := two_less b c ne
    refine ⟨x,b,y,c,ne,good,by omega,?_⟩
    rw [card_filter_eq_iff.mpr (fun z l => all z (mem_erase.mp (mem_erase.mp l).2).2)]
    omega
  · have ex : ∃ y ∈ s, ¬F y := by grind
    obtain ⟨y,c,n⟩ := ex
    have ne : y ≠ x := fun e => n (e ▸ good)
    have d := two_less b c ne
    refine ⟨x,b,y,c,ne,good,by omega,?_⟩
    rw [filter_erase, filter_erase, erase_eq_of_notMem (fun k => n (mem_filter.mp
      (mem_erase.mp k).2).2), card_erase_of_mem a]
    omega

theorem Balance.pair {s : Finset V} (h : Balance s F) :
    ∃ p : V → V, ∀ x ∈ s, p x ∈ s ∧ p (p x) = x ∧ p x ≠ x ∧ (F x ∨ F (p x)) := by
  by_cases e : s.Nonempty
  · obtain ⟨x,a,y,b,c,g,d⟩ := h.choose_pair e
    obtain ⟨p,hp⟩ := Balance.pair d
    let q := fun z => if z = x then y else if z = y then x else p z
    refine ⟨q, fun z hz => ?_⟩
    by_cases ux : z = x
    · subst z; simp [q, c, b, g]
    by_cases uy : z = y
    · subst z; simp [q, c, Ne.symm c, a, g]
    obtain ⟨m,i,n,f⟩ := hp z (by simp [hz,ux,uy])
    simp only [mem_erase] at m
    simp [q,ux,uy,m.1,m.2.1,m.2.2,i,n,f]
  exact ⟨id,fun z a => False.elim (e ⟨z,a⟩)⟩
termination_by s.card
decreasing_by
  exact Nat.lt_of_le_of_lt (card_le_card (erase_subset _ _))
    (card_erase_lt_of_mem a)

end
end MatrixNim
