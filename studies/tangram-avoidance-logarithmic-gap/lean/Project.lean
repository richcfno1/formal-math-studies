import Cuts
import Mathlib.Data.Fintype.Sum
namespace Tangrams
open List
variable {α β : Type} {k : ℕ} {w : List α}

def kept (f : α → Option β) (p : List (List α)) :=
  (p.map (filterMap f)).filter (fun u => !u.isEmpty)

theorem kept_join (f : α → Option β) (p : List (List α)) :
    (kept f p).flatten = p.flatten.filterMap f := by
  rw [filterMap_flatten]
  unfold kept
  generalize map (filterMap f) p = q
  induction q with
  | nil => rfl
  | cons x xs h =>
    cases x <;> simp [h]

theorem kept_perm (f : α → Option β) {p l r : List (List α)}
    (e : p.Perm (l++r)) : (kept f p).Perm (kept f l ++ kept f r) := by
  simpa only [kept,map_append,filter_append] using
    (e.map (filterMap f)).filter (fun u => !u.isEmpty)

theorem HasCuts.projects (h : HasCuts k w) (f : α → Option β) :
    w.filterMap f = [] ∨ HasCuts k (w.filterMap f) := by
  obtain ⟨p,l,r,rfl,_,d,e,_,_,g⟩ := h
  have e' := kept_perm f e
  have eq : (kept f l).flatten = (kept f r).flatten := by rw [kept_join,kept_join,g]
  by_cases u : (kept f l).flatten = []
  · left
    rw [← kept_join]
    apply Perm.eq_nil
    have v := e'.flatten
    rw [flatten_append,←eq,u,nil_append] at v
    exact v
  right
  refine ⟨_,_,_,kept_join f p,?_,?_,e',?_,?_,eq⟩
  · simp [kept]
  · exact (length_filter_le _ _).trans ((length_map _).le.trans d)
  · intro z
    rw [z,flatten_nil] at u
    contradiction
  · intro z
    rw [z,flatten_nil] at eq
    exact u eq

theorem HasCuts.even_length (h : HasCuts k w) : w.length % 2 = 0 := by
  obtain ⟨p,l,r,rfl,_,_,e,_,_,g⟩ := h
  rw [e.flatten.length_eq,flatten_append,length_append,g]
  omega

theorem HasCuts.projection_even (h : HasCuts k w) (f : α → Option β) :
    (w.filterMap f).length % 2 = 0 := by
  rcases h.projects f with e | d
  · simp [e]
  exact d.even_length

theorem Free.rename (h : Free k w) (e : α ≃ β) : Free k (w.map e) := by
  intro x u y eq c
  let f := fun z => some (e.symm z)
  have t : w = x.filterMap f ++ u.filterMap f ++ y.filterMap f := by
    have g := congrArg (filterMap f) eq
    simpa [filterMap_map,Function.comp_def,f] using g
  rcases c.projects f with g | d
  · have g' : u.filterMap f = u.map e.symm := by
      simp [f]
    rw [g',map_eq_nil_iff] at g
    exact c.nonempty g
  exact h _ _ _ t d

end Tangrams
