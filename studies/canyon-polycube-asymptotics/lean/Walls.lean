import Cells
import Mathlib.Tactic.FinCases

open Finset
namespace Canyon

def xy (u : Fin 3) (a b : ℕ) : Cell :=
  if u = 0 then (0,a,b) else if u = 1 then (b,0,a) else (b,a,0)

def wall (u : Fin 3) (x : Line) : Shape :=
  (range x.length).biUnion fun a => (range (ht x a)).image (xy u a)

theorem axis_inj {u : Fin 3} {a b i j : ℕ} (h : xy u a b = xy u i j) : a = i ∧ b = j := by
  unfold xy at h
  split at h
  · simpa using h
  split at h <;> simp at h <;> tauto

theorem wall_size (u : Fin 3) (x : Line) : (wall u x).card = x.sum := by
  rw [wall,card_biUnion]
  · have a := ht_sum x id
    simp only [id_eq,List.map_id] at a
    rw [← a]
    apply sum_congr rfl
    intro j _
    rw [card_image_of_injective _ (fun _ _ e => (axis_inj e).2),card_range]
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro w t g
  obtain ⟨k,_,rfl⟩ := mem_image.mp t
  obtain ⟨l,_,e⟩ := mem_image.mp g
  exact ne (axis_inj e.symm).1

theorem wall_mem {u : Fin 3} {x : Line} {a b : ℕ} :
    xy u a b ∈ wall u x ↔ b < ht x a := by
  constructor
  · intro h
    obtain ⟨j,_,r⟩ := mem_biUnion.mp h
    obtain ⟨k,hk,e⟩ := mem_image.mp r
    obtain ⟨rfl,rfl⟩ := axis_inj e
    exact mem_range.mp hk
  intro h
  have g : a < x.length := by
    by_contra! r
    rw [ht_out r] at h
    omega
  exact mem_biUnion.mpr ⟨a,mem_range.mpr g,mem_image.mpr ⟨b,mem_range.mpr h,rfl⟩⟩

theorem wall_inj {u : Fin 3} {x y : Line} (p : pos x) (z : pos y)
    (h : wall u x = wall u y) : x = y := by
  apply ht_ext p z
  intro i
  have g : ∀ j, j < ht x i ↔ j < ht y i := fun j => by
    rw [← wall_mem (u:=u),← wall_mem (u:=u),h]
  have := g (ht x i)
  have := g (ht y i)
  omega

theorem axis_zero (u : Fin 3) : xy u 0 0 = (0,0,0) := by
  unfold xy; split; · simp
  split <;> simp

theorem wall_connected (u : Fin 3) {x : Line} (p : pos x) {a b : ℕ}
    (r : b < ht x a) : Reach (wall u x) (xy u a b) := by
  induction b with
  | zero =>
    induction a with
    | zero =>
      have k := (wall_mem (u:=u)).mpr r
      rw [axis_zero] at k ⊢
      exact Reach.root k
    | succ a ih =>
      have h := (ht_pos p (a+1)).mp r
      apply Reach.add (ih ((ht_pos p _).mpr (by omega))) (wall_mem.mpr r)
      unfold xy; split
      · simp [touch]
      split <;> simp [touch]
  | succ b ih =>
    apply Reach.add (ih (by omega)) (wall_mem.mpr r)
    unfold xy; split
    · simp [touch]
    split <;> simp [touch]

theorem wall_poly (u : Fin 3) {x : Line} (p : pos x) (e : x ≠ []) :
    Poly (wall u x) := by
  refine ⟨?_,?_,?_⟩
  · rw [← axis_zero u,wall_mem,ht_pos p]
    exact List.length_pos_iff.mpr e
  · intro w h
    obtain ⟨j,_,r⟩ := mem_biUnion.mp h
    obtain ⟨k,_,rfl⟩ := mem_image.mp r
    unfold xy
    split
    · simp;omega
    split <;> simp <;> omega
  intro w h
  obtain ⟨j,_,r⟩ := mem_biUnion.mp h
  obtain ⟨k,g,rfl⟩ := mem_image.mp r
  exact wall_connected u p (mem_range.mp g)

theorem wall_coord {x : Line} {u : Fin 3} {a b c : ℤ}
    (h : (a,b,c) ∈ wall u x) : (u=0 → a=0) ∧ (u=1 → b=0) ∧ (u=2 → c=0) := by
  obtain ⟨j,_,r⟩ := mem_biUnion.mp h
  obtain ⟨k,_,e⟩ := mem_image.mp r
  fin_cases u <;> simp [xy] at e ⊢ <;> omega

theorem wall_rule (u : Fin 3) (x : Line) {cut : ℤ} (g : 0 ≤ cut) :
    Rule cut (wall u x) := by
  constructor
  · intro a b c h k
    obtain ⟨j,_,r⟩ := mem_biUnion.mp h
    obtain ⟨l,d,e⟩ := mem_image.mp r
    have p : xy u j (l-1) = (a-1,b,c) := by
      fin_cases u <;> simp [xy] at e ⊢ <;> omega
    rw [← p,wall_mem]
    have := mem_range.mp d
    omega
  intro a b c h k
  fin_cases u
  · left
    intro i j m
    have r := (wall_coord h).1 rfl
    have t := (wall_coord m).1 rfl
    omega
  · left
    intro i j m
    have r := (wall_coord h).2.1 rfl
    have t := (wall_coord m).2.1 rfl
    rw [t,← r] at m
    exact k i m
  · right
    intro i j m
    have r := (wall_coord h).2.2 rfl
    have t := (wall_coord m).2.2 rfl
    rw [t,← r] at m
    exact k i m

end Canyon
