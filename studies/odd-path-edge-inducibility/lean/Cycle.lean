import PathGraph
import Mathlib.Algebra.Group.Fin.Basic

/-! Arbitrary cyclic blow-ups, including empty parts. -/
namespace OddPaths
open Finset
noncomputable section

abbrev Slot (k : ℕ) := Fin (k+1)
abbrev Sizes (k : ℕ) := Slot k → ℕ
variable {k : ℕ}

theorem turn (h : 4 ≤ k) (i : Slot k) : (i+1)+1 ≠ i := by
  intro p
  have a := congrArg Fin.val p
  rw [Fin.val_add_one] at a
  split at a
  · next e =>
    have b := congrArg Fin.val e
    rw [Fin.val_last,Fin.val_add_one] at b
    split at b <;> omega
  · rw [Fin.val_add_one] at a
    split at a
    · next e => rw [e,Fin.val_last] at a; omega
    · omega

def link (i j : Slot k) := i+1=j ∨ j+1=i

def walk (a : Slot k) (i : Fin k) := i.succ+a

theorem walk_ne (a : Slot k) (i : Fin k) : walk a i ≠ a := by
  intro h
  have e : i.succ = 0 := add_right_cancel (h.trans (zero_add a).symm)
  exact Fin.succ_ne_zero i e

theorem walk_inj (a : Slot k) : Function.Injective (walk a) :=
  fun _ _ h => Fin.succ_injective _ (add_right_cancel h)

abbrev Others (a : Slot k) := {i : Slot k // i ≠ a}
def skip (a : Slot k) (i : Fin k) : Others a := ⟨walk a i,walk_ne a i⟩

theorem others_size (a : Slot k) : Fintype.card (Others a) = k := by
  have e : univ.filter (fun i : Slot k => i ≠ a) = univ.erase a := by ext; simp
  unfold Others
  rw [Fintype.card_subtype,e,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  rfl

theorem skip_bij (a : Slot k) : Function.Bijective (skip a) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨fun _ _ e => walk_inj a (congrArg Subtype.val e),by rw [others_size,Fintype.card_fin]⟩

theorem walk_step (a : Slot k) (i j : Fin k) :
    walk a i + 1 = walk a j ↔ i.val + 1 = j.val := by
  unfold walk
  rw [add_right_comm,add_left_inj,Fin.ext_iff,Fin.val_add_one]
  split
  · next e =>
    have := congrArg Fin.val e
    simp only [Fin.val_succ,Fin.val_last] at this ⊢
    omega
  · simp

theorem walk_link (a : Slot k) (i j : Fin k) :
    link (walk a i) (walk a j) ↔ near i j := by
  rw [link,walk_step,walk_step,near]

abbrev Point (s : Sizes k) := Σ i : Slot k, Fin (s i)
abbrev Arc (s : Sizes k) := Σ i : Slot k, Fin (s i) × Fin (s (i+1))

def arc {s : Sizes k} : Arc s → Point s × Point s
  | ⟨i,x,y⟩ => (⟨i,x⟩,⟨i+1,y⟩)

theorem arc_inj (s : Sizes k) : Function.Injective (arc (s := s)) := by
  rintro ⟨i,x,y⟩ ⟨j,u,v⟩ e
  simp only [arc,Prod.mk.injEq,Sigma.mk.inj_iff] at e
  obtain ⟨⟨rfl,b⟩,_,c⟩ := e
  rw [eq_of_heq b,eq_of_heq c]

theorem step_iff {s : Sizes k} (x y : Point s) :
    (x,y) ∈ univ.image (arc (s := s)) ↔ x.fst + 1 = y.fst := by
  constructor
  · intro m
    obtain ⟨⟨i,a,b⟩,_,e⟩ := mem_image.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl
  · obtain ⟨i,a⟩ := x
    obtain ⟨j,b⟩ := y
    change i+1=j → _
    rintro rfl
    exact mem_image.mpr ⟨⟨i,a,b⟩,mem_univ _,rfl⟩

def cycle (s : Sizes k) (h : 4 ≤ k) : Graph (Point s) where
  edges := univ.image arc
  unique := by
    intro x y u v
    rw [step_iff] at u v
    exact turn h x.fst (by rw [u,v])

theorem cycle_adj {s : Sizes k} (h : 4 ≤ k) (x y : Point s) :
    (cycle s h).adj x y ↔ link x.fst y.fst := by
  rw [Graph.adj,cycle,link]
  exact or_congr (step_iff _ _) (step_iff _ _)

theorem cycle_size (s : Sizes k) (h : 4 ≤ k) :
    (cycle s h).size = ∑ i, s i*s (i+1) := by
  rw [Graph.size,cycle,card_image_of_injective _ (arc_inj s),card_univ]
  simp only [Arc,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]

end
end OddPaths
