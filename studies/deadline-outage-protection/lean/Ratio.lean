import Small
import Overlap

/-! The exact worst loss from stopping at a deletion-minimal protection set. -/
namespace Outage

open Finset

variable {J : Type} [Fintype J] {W : J → Finset ℕ} {H E : Finset ℕ} {b : ℕ}

theorem local_large (hw : Windows W) (h : Minimal W b H)
    {Z : Finset ℕ} (z : Robust W Z b) : H.card ≤ 2 * Z.card := by
  classical
  choose I hi hit _ tight short using fun t : ↥H => critical hw h.1 (h.2 t t.property)
  let F := univ.image I
  have cover : Covers H F := by
    intro t ht
    let a : ↥H := ⟨t,ht⟩
    exact mem_biUnion.mpr ⟨I a,mem_image.mpr ⟨a,mem_univ _,rfl⟩,hit a⟩
  refine factor_two cover ?_ ?_
  · intro L hl
    obtain ⟨t,_,rfl⟩ := mem_image.mp hl
    exact hi t
  intro L hl
  obtain ⟨t,_,rfl⟩ := mem_image.mp hl
  rw [tight t]
  exact ((interval_test hw).mp z (I t) (hi t)).resolve_left (short t).not_ge

def forks (b : ℕ) (j : Bool) : Finset ℕ :=
  if j then Icc b (b+b-1) else Icc 1 b

theorem fork_windows (b : ℕ) : Windows (forks b) := by
  intro j u hu v hv k uk kv
  unfold forks at *
  split_ifs at * <;> exact mem_Icc.mpr ⟨(mem_Icc.mp hu).1.trans uk,kv.trans (mem_Icc.mp hv).2⟩

theorem fork_test (hb : 3 ≤ b) :
    Robust (forks b) H b ↔ Hits H (forks b false) ∧ Hits H (forks b true) := by
  have size : ∀ j, (forks b j).card = b := by
    intro j
    rw [forks]
    split <;> rw [Nat.card_Icc] <;> omega
  rw [cut_test]
  constructor
  · intro h
    have e := fun j => (single.mp (h {j})).resolve_left (size j).le.not_gt
    exact ⟨e false,e true⟩
  rintro ⟨h,k⟩ S
  by_cases empty : S.card = 0
  · right
    omega
  by_cases one : S.card = 1
  · obtain ⟨j,rfl⟩ := card_eq_one.mp one
    apply single.mpr
    cases j
    · exact Or.inr h
    exact Or.inr k
  have eq : S = univ := by
    apply eq_of_subset_of_card_le (subset_univ S)
    simp
    omega
  have sub : Icc 1 (b+b-1) ⊆ slots (forks b) S := by
    intro t ht
    obtain ⟨a,c⟩ := mem_Icc.mp ht
    rw [eq]
    rcases le_total t b with e|e
    · exact mem_biUnion.mpr ⟨false,mem_univ _,mem_Icc.mpr ⟨a,e⟩⟩
    exact mem_biUnion.mpr ⟨true,mem_univ _,mem_Icc.mpr ⟨e,c⟩⟩
  left
  refine le_trans ?_ (card_le_card sub)
  simp [eq,Nat.card_Icc]
  omega

theorem fork_sharp (hb : 3 ≤ b) :
    Minimal (forks b) b {1,b+b-1} ∧ Opt (forks b) b {b} ∧
      ({1,b+b-1} : Finset ℕ).card = 2 := by
  have lo : b ≤ b+b-1 := by omega
  have ne : 1 ≠ b+b-1 := by omega
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩, by simp [ne]⟩
  · exact (fork_test hb).mpr ⟨⟨1,by simp,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩,
      ⟨b+b-1,by simp,mem_Icc.mpr ⟨lo,le_rfl⟩⟩⟩
  · intro t ht h
    have a := (fork_test hb).mp h
    obtain ⟨u,hu,ui⟩ := a.1
    obtain ⟨v,hv,vi⟩ := a.2
    simp [forks] at hu hv ui vi ht
    omega
  · exact (fork_test hb).mpr ⟨⟨b,by simp,mem_Icc.mpr ⟨by omega,le_rfl⟩⟩,
      ⟨b,by simp,mem_Icc.mpr ⟨le_rfl,lo⟩⟩⟩
  intro Z z
  obtain ⟨t,ht,_⟩ := ((fork_test hb).mp z).1
  rw [card_singleton]
  exact card_pos.mpr ⟨t,ht⟩

theorem local_iff (b : ℕ) :
    (∀ (J : Type) [Fintype J] (W : J → Finset ℕ) (H : Finset ℕ),
      Windows W → Minimal W b H → Opt W b H) ↔ b ≤ 2 := by
  constructor
  · intro f
    by_contra! e
    obtain ⟨h,k,eq⟩ := fork_sharp e
    have le := (f _ _ _ (fork_windows b) h).2 _ k.1
    rw [eq,card_singleton] at le
    omega
  intro le _ _ _ _ _ h
  exact local_small h le

end Outage
