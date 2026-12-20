import Sharp

/-! Sharpness of the next possible score. The complementary-pair
construction works in every uniformity k ≥ 2. -/
namespace Cross
open Finset
abbrev Ground (k : ℕ) := Fin (2*k)
def part {k : ℕ} (X : Block (Ground k)) : Class (Ground k) := {X,Xᶜ}
def baseline (k : ℕ) : Family (Ground k) := (univ.powersetCard k).image part

variable {k : ℕ} {C D : Class (Ground k)} {X Y : Block (Ground k)}

theorem complement (s : X.card = k) : Xᶜ.card = k := by
  rw [card_compl,s,Fintype.card_fin]; omega

theorem pair_member (c : C ∈ baseline k) (x : X ∈ C) :
    X.card = k ∧ C = part X := by
  obtain ⟨Y,y,rfl⟩ := mem_image.mp c
  have m := (mem_powersetCard.mp y).2
  simp only [part,mem_insert,mem_singleton] at x
  rcases x with rfl|rfl
  · exact ⟨m,rfl⟩
  · exact ⟨complement m,by simp only [part,compl_compl,Finset.pair_comm]⟩

theorem pair_size (h : 2 ≤ k) (c : C ∈ baseline k) : C.card = 2 := by
  obtain ⟨X,t,rfl⟩ := mem_image.mp c
  have e := (mem_powersetCard.mp t).2
  have n : X ≠ Xᶜ := by
    obtain ⟨x,a⟩ := card_pos.mp (show 0 < X.card by omega)
    intro u
    exact mem_compl.mp (u ▸ a : x ∈ Xᶜ) a
  simp [part,n]

theorem baseline_count (h : 2 ≤ k) : (baseline k).card * 2 = Nat.choose (2*k) k := by
  have dis : (↑(baseline k) : Set (Class (Ground k))).PairwiseDisjoint id := by
    intro C c D d n
    apply disjoint_left.mpr
    intro X x y
    exact n ((pair_member c x).2.trans (pair_member d y).2.symm)
  have e : (baseline k).biUnion id = univ.powersetCard k := by
    ext X
    constructor
    · intro w
      obtain ⟨C,c,x⟩ := mem_biUnion.mp w
      exact mem_powersetCard.mpr ⟨subset_univ _,(pair_member c x).1⟩
    · intro w
      exact mem_biUnion.mpr ⟨part X,mem_image_of_mem _ w,by simp [part]⟩
  have t := congrArg Finset.card e
  rw [card_biUnion dis,card_powersetCard,card_univ,Fintype.card_fin] at t
  calc
    _ = ∑ _ ∈ baseline k, 2 := by simp
    _ = ∑ Z ∈ baseline k, (id Z).card := sum_congr rfl fun _ c => (pair_size h c).symm
    _ = _ := t

theorem baseline_valid (h : 2 ≤ k) : Valid k (baseline k) := by
  refine ⟨h,?_,fun _ c => (pair_size h c).ge,fun _ c _ x => (pair_member c x).1,?_,?_⟩
  · have a := Nat.choose_le_middle 1 (2*k)
    rw [Nat.choose_one_right,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      ← baseline_count h] at a
    omega
  · intro C c X x Y y n
    rw [(pair_member c x).2] at y
    simp only [part,mem_insert,mem_singleton] at y
    rw [y.resolve_left n.symm]
    exact subset_compl_iff_disjoint_right.mp (by simp)
  · intro C c D d n X x Y y
    rw [← not_disjoint_iff]
    intro a
    obtain ⟨p,r⟩ := pair_member c x
    obtain ⟨q,s⟩ := pair_member d y
    have m : X = Yᶜ := eq_of_subset_of_card_le (subset_compl_iff_disjoint_right.mpr a)
      (by rw [p,complement q])
    apply n
    rw [r,s,m]
    simp only [part,compl_compl,Finset.pair_comm]

theorem baseline_score (h : 2 ≤ k) : score (baseline k) = Nat.choose (2*k) k := by
  rw [pair_score _ (fun _ c => pair_size h c),baseline_count h]

theorem runner_up : Valid 3 (baseline 3) ∧ score (baseline 3) = 20 ∧ ¬Affine (baseline 3) := by
  have e : score (baseline 3) = 20 := baseline_score (by decide : 2 ≤ 3)
  refine ⟨baseline_valid (by decide),e,?_⟩
  intro a
  have q := (affine_data a).2
  omega

end Cross
