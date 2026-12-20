import Zigzag

/-!
The base is the square of a path, ordered by idx. The apex is placed last.
In this order all later neighbours of any vertex are pairwise adjacent.
-/
namespace Wiener
open Finset
open scoped Classical

variable {m : ℕ}

theorem simple_cone (m : ℕ) : Simple (cone m) := by
  constructor
  · intro u v h
    cases u <;> cases v <;> simp [cone] at *
    exact ⟨Ne.symm h.1,h.2.2,h.2.1⟩
  · intro u
    cases u <;> simp [cone]

private theorem base_reach (hm : 2 ≤ m) (x y : Base m) :
    Reach (fun a b => a ≠ none ∧ b ≠ none ∧ cone m a b) (some x) (some y) := by
  have path {a b : Vertex m} {d : ℕ} (walk : Walk (Zig.dir m) a b d) (ha : a ≠ none) :
      Reach (fun u v => u ≠ none ∧ v ≠ none ∧ cone m u v) a b := by
    induction walk with
    | refl u => exact (Walk.refl u).reach
    | @cons u v w k e _ ih =>
      have hv : v ≠ none := by
        intro eq
        subst v
        cases u <;> contradiction
      have he : cone m u v := ((Zig.good m).edge u v).mpr (Or.inl e)
      exact (Walk.one (D:=fun x y => x ≠ none ∧ y ≠ none ∧ cone m x y)
        (x:=u) (y:=v) ⟨ha,hv,he⟩).reach.trans (ih hv)
  exact path (Zig.connected hm x.1 y.1 x.2 y.2).shortest (by simp)

theorem two_cone (m : ℕ) (hm : 2 ≤ m) : TwoConnected (cone m) := by
  have toZ (u : Vertex m) : Reach (cone m) u none := by
    cases u
    · exact (Walk.refl _).reach
    · exact (Walk.one (by trivial : cone m _ none)).reach
  have fromZ (u : Vertex m) : Reach (cone m) none u := by
    cases u
    · exact (Walk.refl _).reach
    · exact (Walk.one (by trivial : cone m none _)).reach
  refine ⟨?_,fun u v => (toZ u).trans (fromZ v),?_⟩
  · simp only [Vertex,Base,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  intro a u v hu hv
  cases a with
  | none =>
    cases u <;> cases v <;> first | contradiction | exact base_reach hm _ _
  | some x =>
    let E := fun u v => u ≠ some x ∧ v ≠ some x ∧ cone m u v
    have toH : Reach E u none := by
      cases u with
      | none => exact (Walk.refl _).reach
      | some y => exact (Walk.one (show E (some y) none from ⟨hu,by simp,by trivial⟩)).reach
    have fromH : Reach E none v := by
      cases v with
      | none => exact (Walk.refl _).reach
      | some y => exact (Walk.one (show E none (some y) from ⟨by simp,hv,by trivial⟩)).reach
    exact toH.trans fromH

namespace Shape
def pos : Vertex m → ℕ
  | none => 2*m
  | some x => idx x

theorem small (x : Base m) : idx x < 2*m := by
  unfold idx
  split <;> omega

theorem unique : Function.Injective (@idx m) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  cases a <;> cases b <;> simp [idx,Fin.ext_iff] at * <;> omega

theorem inj : Function.Injective (@pos m) := by
  intro u v h
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some y => exact False.elim ((Nat.ne_of_lt (small y)) h.symm)
  | some x =>
    cases v with
    | none => exact False.elim ((Nat.ne_of_lt (small x)) h)
    | some y => exact congrArg some (unique h)

theorem exists_at (t : ℕ) (h : t < 2*m) : ∃ x : Base m, idx x = t := by
  refine ⟨(⟨t/2, by omega⟩, decide (t%2=1)),?_⟩
  simp only [idx,decide_eq_true_eq]
  split <;> omega

theorem later (x y z : Vertex m) (xy : cone m x y) (xz : cone m x z)
    (l : pos x ≤ pos y) (r : pos x ≤ pos z) (ne : y ≠ z) : cone m y z := by
  cases y <;> cases z <;> try contradiction
  any_goals trivial
  rename_i y z
  have dne := inj.ne ne
  cases x with
  | none => exact False.elim ((Nat.not_le.mpr (small y)) l)
  | some x =>
    have ny := unique.ne xy.1
    have nz := unique.ne xz.1
    simp only [pos,cone,ne_eq,Option.some.injEq] at *
    exact ⟨ne, by omega,by omega⟩

end Shape


open Shape in
theorem chordal_cone (m : ℕ) : Chordal (cone m) := by
  intro r hr c hc edges
  obtain ⟨i,_,least⟩ := exists_min_image univ (fun j => pos (c j))
    ⟨⟨0,by omega⟩,mem_univ _⟩
  let j : Fin r := ⟨if i.val = 0 then r-1 else i.val-1,by split <;> omega⟩
  let k : Fin r := ⟨if i.val+1 = r then 0 else i.val+1,by split <;> omega⟩
  have prev : cycleAdjacent r i.val j.val := by
    unfold j cycleAdjacent
    simp only
    split <;> omega
  have next : cycleAdjacent r i.val k.val := by
    unfold k cycleAdjacent
    simp only
    split <;> omega
  have pair : j.val ≠ k.val ∧ ¬cycleAdjacent r j.val k.val := by
    unfold j k cycleAdjacent
    simp only
    split_ifs <;> simp only [false_and, or_false, false_or, true_and] <;> omega
  exact ⟨j,k,pair.2,later (c i) (c j) (c k) (edges i j prev) (edges i k next)
    (least _ (mem_univ j)) (least _ (mem_univ k))
    (hc.ne (fun e => pair.1 (congrArg Fin.val e)))⟩

open Shape in
theorem four_cone (m : ℕ) (u : Vertex m) (hu : u ≠ none) :
    (Finset.univ.filter fun v : Vertex m => v ≠ none ∧ cone m u v).card ≤ 4 := by
  rcases u with _|x
  · contradiction
  let i := idx x
  let S := Finset.univ.filter fun v : Vertex m => v ≠ none ∧ cone m (some x) v
  let T : Finset ℕ := {i-2,i-1,i+1,i+2}
  have sub : S.image pos ⊆ T := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    obtain ⟨ne,e⟩ := (mem_filter.mp hv).2
    rcases v with _|y
    · contradiction
    have diff := unique.ne e.1
    unfold cone at e
    simp only [T, i, pos, mem_insert, mem_singleton]
    omega
  have size : T.card ≤ 4 := by
    have a := card_insert_le (i-2) ({i-1,i+1,i+2} : Finset ℕ)
    have b := card_insert_le (i-1) ({i+1,i+2} : Finset ℕ)
    have c := card_insert_le (i+1) ({i+2} : Finset ℕ)
    rw [card_singleton] at c
    unfold T
    omega
  have e := le_trans (card_le_card sub) size
  rwa [card_image_of_injective _ inj] at e

open Shape in
theorem triangle_cone (m : ℕ) (hm : 2 ≤ m) (u v : Vertex m) (hu : u ≠ none)
    (hv : v ≠ none) (uv : cone m u v) :
    ∃ w : Vertex m, w ≠ none ∧ cone m u w ∧ cone m v w := by
  rcases u with _|x
  · contradiction
  rcases v with _|y
  · contradiction
  have d := unique.ne uv.1
  have a := small x
  have b := small y
  unfold cone at uv
  have existsIndex : ∃ t, t < 2*m ∧ t ≠ idx x ∧ t ≠ idx y ∧
      idx x ≤ t+2 ∧ t ≤ idx x+2 ∧ idx y ≤ t+2 ∧ t ≤ idx y+2 := by
    by_cases p : idx x + 2 = idx y
    · exact ⟨idx x+1,by omega⟩
    by_cases q : idx y + 2 = idx x
    · exact ⟨idx y+1,by omega⟩
    by_cases l : 0 < min (idx x) (idx y)
    · exact ⟨min (idx x) (idx y)-1,by omega⟩
    exact ⟨2,by omega⟩
  obtain ⟨t,ht,nx,ny,xt,tx,yt,ty⟩ := existsIndex
  obtain ⟨z,hz⟩ := exists_at t ht
  subst t
  exact ⟨some z,by simp,⟨fun e => nx (congrArg idx e.symm),xt,tx⟩,
    ⟨fun e => ny (congrArg idx e.symm),yt,ty⟩⟩

end Wiener
