import Wide

open Finset
namespace Canyon

def good (l n : ℕ) := (strips l n).filter fun x => 3 ≤ x.length ∧ l < peak x

def short (n : ℕ) := (range 3).biUnion (box n)
def small (n : ℕ) := (range (n+1)).biUnion fun i =>
    (box 2 i).filter fun x => x.sum+x.sum=n

theorem short_bound (n : ℕ) : ((short n).card:ℝ)*q^n ≤ ((n:ℝ)+1)^2 := by
  have s : (short n).card ≤ 1+n+n^2 := by
    unfold short
    apply card_biUnion_le.trans
    simp [sum_range_succ,box_count]
  apply (mul_le_of_le_one_right (by positivity) (pow_le_one₀ qpos.le qle (n:=n))).trans
  have a : ((short n).card:ℝ) ≤ 1+n+(n:ℝ)^2 := by exact_mod_cast s
  nlinarith

theorem small_bound (n : ℕ) : ((small n).card:ℝ)*q^n ≤ n+1 := by
  let F := fun i => (box 2 i).filter fun x => x.sum+x.sum=n
  have s : ∀ i ∈ range (n+1), ((F i).card:ℝ)*q^n ≤ 1 := by
    intro i _
    let f := fun a : ℕ => a+a
    have u : ∀ x : Line, (x.map f).sum = x.sum + x.sum := by
      intro x
      simp [f,List.sum_map_add]
    have r : ∀ x ∈ F i, (x.map f).sum ≤ n :=
      fun x hx => le_of_eq ((u x).trans (mem_filter.mp hx).2)
    apply (mass_bound (f:=fun x => (x.map f).sum) (filter_subset _ (box 2 i)) r).trans
    rw [box_mass]
    apply pow_le_one₀ (sum_nonneg fun _ _ => pow_nonneg qpos.le _)
    rw [show Icc 1 2 = ({1,2} : Finset ℕ) by decide]
    norm_num [f,q]
  simpa only [card_range,Nat.cast_add,Nat.cast_one,mul_one] using
    family_bound F (s:=small n) (t:=range (n+1)) (Subset.refl _) s

theorem bad_bound (l n : ℕ) (h : l ≤ 2) :
    (ways l n:ℝ)*q^n ≤ ((good l n).card:ℝ)*q^n + 2*((n:ℝ)+1)^2 := by
  have g : strips l n ⊆ good l n ∪ short n ∪ small n := by
    intro x hx
    by_cases t : 3 ≤ x.length ∧ l < peak x
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,t⟩))
    obtain ⟨p,r⟩ := mem_filter.mp hx
    obtain ⟨j,hj,b⟩ := mem_biUnion.mp p
    obtain ⟨m,z,_⟩ := mem_box.mp b
    by_cases k : x.length < 3
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),b⟩))
    have y : peak x ≤ l := by omega
    have d : x ∈ box 2 j :=
      mem_box.mpr ⟨m,z,fun _ hr => (mem_le hr).trans (by omega)⟩
    rw [cost_eq,cap_full y] at r
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨d,r⟩⟩)
  have u : ways l n ≤ (good l n).card + (short n).card + (small n).card :=
    (card_le_card g).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have v := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr u) (pow_nonneg qpos.le n)
  push_cast at v
  nlinarith [small_bound n,short_bound n]

end Canyon
