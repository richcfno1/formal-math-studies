import Edges
import Source
namespace Nonchalant
open List

abbrev Mark := Letter × Bool
abbrev Seq := List Mark

def first (m : Mark) : Tile := if m.2 then 10 else 0

def group (m : Mark) : Walk := first m :: (pattern m.1).tail

def route (s : Seq) := 11 :: (s.flatMap group ++ [12])

def body (w : Walk) : Word := w.flatMap tile

def board (s : Seq) := body (route s)

theorem route_path (s : Seq) : Path (route s) := by
  suffices ∀ (i : Tile), i=11 ∨ i=9 → Path (i :: (s.flatMap group ++ [12])) from
    this 11 (.inl rfl)
  induction s with
  | nil =>
    rintro i (rfl|rfl) <;> exact .step (by decide) .last
  | cons m s ih =>
    have tailPath := ih 9 (.inr rfl)
    have f : ∀ i : Tile, i=11 ∨ i=9 → ∀ a b, edge i (first (a,b)) = true := by decide
    have e : ∀ i : Letter, i=0 ∨ i=1 ∨ i=2 := by decide
    intro i hi
    apply Path.step (f i hi m.1 m.2)
    obtain ⟨a,b⟩ := m
    rcases e a with rfl|rfl|rfl <;> cases b <;>
      exact .step (by decide) (.step (by decide) (.step (by decide)
        (.step (by decide) (.step (by decide) tailPath))))

theorem SF.fresh {w : Walk} (s : SF w) {i : Tile} (n : i∉w) : SF (i::w) := by
  intro z ne u
  rcases infix_cons_iff.mp u with v|v
  · have m : i∈z := by
      cases z with
      | nil => contradiction
      | cons a z =>
        have h := (cons_prefix_cons.mp v).1
        simp [h]
    have h := v.sublist.count_le i
    rw [count_append,count_cons_self,count_eq_zero_of_not_mem n] at h
    have t := count_pos_iff.mpr m
    omega
  · exact s z ne v

theorem tagged (s : Seq) : (s.flatMap group).map tag=(s.map Prod.fst).flatMap pattern := by
  have f : ∀ m : Mark, (group m).map tag=pattern m.1 := by
    rintro ⟨a,b⟩
    exact (show ∀ a b, (group (a,b)).map tag=pattern a from by decide) a b
  induction s with
  | nil => rfl
  | cons m s ih => rw [flatMap_cons,map_append,f,ih,map_cons,flatMap_cons]

theorem route_free {s : Seq} (h : SF (s.map Prod.fst)) : SF ((route s).map tag) := by
  have f : ∀ i, (11 : Tile)∉pattern i ∧ (12 : Tile)∉pattern i := by decide
  have g : (11 : Tile)∉(s.map Prod.fst).flatMap pattern := by
    rw [mem_flatMap]
    rintro ⟨i,_,a⟩
    exact (f i).1 a
  have u : (12 : Tile)∉((s.map Prod.fst).flatMap pattern).reverse := by
    rw [mem_reverse,mem_flatMap]
    rintro ⟨i,_,a⟩
    exact (f i).2 a
  have t := ((pattern_free h).rev.fresh u).rev
  rw [reverse_cons,reverse_reverse] at t
  rw [route,map_cons,map_append,tagged]
  exact t.fresh (by simp [g,tag])
end Nonchalant
