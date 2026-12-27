import UTClade

/-! # Recovering the number of leaves attached directly at every height -/

namespace TreeD
open Finset
noncomputable section
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nontrivial X] [Nontrivial Y]
variable (G : Space X) (H : Space Y) {i j : ℕ} {x : X}

theorem occurs (x : X) : ∃ i, 0 < i ∧ x ∈ clade G i := by
  obtain ⟨y,hy⟩ := exists_ne x
  exact ⟨G.d x y, Nat.pos_of_ne_zero (mt (G.sep _ _).mp hy.symm),
    (in_clade G).mpr ⟨y,rfl⟩⟩

def parent (x : X) : ℕ := Nat.find (occurs G x)
def attached (i : ℕ) := univ.filter (fun x => parent G x = i)
def below (j i : ℕ) := 0 < j ∧ j < i ∧ cooccur G j i

theorem parent_spec (x : X) : 0 < parent G x ∧ x ∈ clade G (parent G x) :=
  Nat.find_spec (occurs G x)

theorem path (hi : 0 < i) :
    x ∈ clade G i ↔ parent G x = i ∨ below G (parent G x) i := by
  obtain ⟨hp,hc⟩ := parent_spec G x
  constructor
  · intro hx
    have h : parent G x ≤ i := Nat.find_min' (occurs G x) ⟨hi,hx⟩
    rcases h.eq_or_lt with e|l
    · exact Or.inl e
    · exact Or.inr ⟨hp,l,x,hc,hx⟩
  rintro (e|h)
  · exact e ▸ hc
  exact nested G hp h.2.1.le h.2.2 hc

theorem decomposition (hi : 0 < i) :
    (clade G i).card =
      (∑ j ∈ range i, if below G j i then (attached G j).card else 0) +
      (attached G i).card := by
  let F (j : ℕ) : Finset X := if j=i ∨ below G j i then attached G j else ∅
  have hF {x j} : x ∈ F j ↔ (j=i ∨ below G j i) ∧ parent G x = j := by
    by_cases h : j=i ∨ below G j i <;> simp [F,h,attached]
  have hd : (↑(range (i+1)) : Set ℕ).PairwiseDisjoint F := by
    intro a _ b _ e
    apply disjoint_left.mpr
    intro x hx hx'
    exact e (((hF.mp hx).2).symm.trans (hF.mp hx').2)
  have he : clade G i = (range (i+1)).biUnion F := by
    ext x
    rw [path G hi,mem_biUnion]
    constructor
    · intro h
      refine ⟨parent G x,mem_range.mpr ?_,hF.mpr ⟨h,rfl⟩⟩
      rcases h with h|⟨_,h,_⟩ <;> omega
    rintro ⟨j,_,hj⟩
    rw [(hF.mp hj).2]
    exact (hF.mp hj).1
  rw [he,card_biUnion hd,sum_range_succ,show F i = attached G i by simp [F]]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hn := (mem_range.mp hj).ne
  simp [F,hn]
  split <;> simp_all only [Finset.card_empty]

omit [Nontrivial X] [Nontrivial Y] in
theorem below_eq (h : Observed G H) (i j : ℕ) : below G i j ↔ below H i j := by
  unfold below
  by_cases hi : 0 < i
  · by_cases hj : i < j
    · rw [h.2 _ _ hi hj]
    simp [hj]
  simp [hi]

theorem attachment_eq (h : Observed G H) (i : ℕ) : (attached G i).card = (attached H i).card := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : 0 < i
    · have hc := clade_eq G H h hi
      rw [decomposition G hi,decomposition H hi] at hc
      have he : (∑ j ∈ range i, if below G j i then (attached G j).card else 0) =
          ∑ j ∈ range i, if below H j i then (attached H j).card else 0 := by
        refine sum_congr rfl fun j hj => ?_
        simp only [ih _ (mem_range.mp hj),below_eq G H h]
      rw [he] at hc
      omega
    have h1 (x : X) : parent G x ≠ i := by have := (parent_spec G x).1;omega
    have h2 (y : Y) : parent H y ≠ i := by have := (parent_spec H y).1;omega
    simp [attached,h1,h2]

end
end TreeD
