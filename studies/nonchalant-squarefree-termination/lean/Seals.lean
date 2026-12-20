import SealCheck
import Walk
import TileMarks
import LocalTiles
namespace Nonchalant
open List

theorem board_free {s : Seq} (h : SF (s.map Prod.fst)) : SF (board s) :=
  tileCoding.lift (route_free h) (route_path s).localCheck

theorem gap_limit  {i : Tile} {p : Nat} {a : Letter} (h : Allowed (tile i) p a) :
    (p=0 ∧ i≠11) ∨ (p=(tile i).length ∧ i≠12) ∨
    (i=10 ∧ (p<38 ∨ (p=38 ∧ a=1))) := by
  have g := gap_test
  simp only [gapsB,allN_spec,all_eq_true,mem_range,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,beq_iff_eq,decide_eq_true_eq] at g
  obtain ⟨l,s⟩ := h
  simpa [or_assoc] using ((g i p (by omega) a).resolve_left (fun f => f ((free_spec _).mpr s)))

theorem seam {i j : Tile} (h : edge i j=true) (a : Letter) :
    ¬Allowed (tile i++tile j) (tile i).length a := by
  have g := seam_test
  simp only [seamsB,allN_spec,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff] at g
  exact fun t => ((g i j).resolve_left (fun q => q h)) a ((free_spec _).mpr t.2)

theorem Path.limit {i : Tile} {w : Walk} (u : Path (i::w)) (n : 10∉w)
    {p : Nat} {a : Letter} (h : Allowed (body (i::w)) p a) :
    (p=0 ∧ i≠11) ∨ (i=10 ∧ (p<38 ∨ (p=38 ∧ a=1))) := by
  induction w generalizing i p with
  | nil =>
    cases u with
    | last =>
      rw [body,flatMap_cons,flatMap_nil,append_nil] at h
      rcases gap_limit h with t|t|t
      · exact .inl t
      · exact False.elim (t.2 rfl)
      · exact .inr t
  | cons j w ih =>
    cases u with
    | step e g =>
      change Allowed (tile i++body (j::w)) p a at h
      have r : p<(tile i).length := by
        apply Nat.lt_of_not_ge
        intro l
        rcases ih g (fun q => n (mem_cons_of_mem _ q)) (h.right l) with b|b
        · have t : p=(tile i).length := by omega
          subst p
          change Allowed (tile i++(tile j++body w)) _ _ at h
          rw [←append_assoc] at h
          exact seam e a (h.left (by simp))
        · exact n (by simp [b.1])
      rcases gap_limit (h.left (by omega)) with b|b|b
      · exact .inl b
      · omega
      · exact .inr b

theorem closed {w : Walk} (u : Path (11::w)) (n : 10∉w) : Stops 0 (body (11::w)) := by
  apply Stops.halt
  intro q b t
  rcases u.limit n t with h|h
  · exact h.2 rfl
  · exact (show (11 : Tile) ≠ 10 by decide) h.1

theorem restore {v w : Walk} (u : Path (v++10::w)) (n : 10∉w)
    (s : SF (body (v++0::w))) : Greedy (body (v++10::w)) (body (v++0::w)) := by
  have t : ins (tile 10) 38 1=tile 0 := by decide
  have j : 38≤(tile 10).length := by decide
  simp only [body,flatMap_append,flatMap_cons] at s ⊢
  let x := v.flatMap tile
  have e : ins (x++(tile 10++w.flatMap tile)) (x.length+38) 1=
      x++(tile 0++w.flatMap tile) := by rw [insert_right,insert_left _ _ j,t]
  refine ⟨x.length+38,1,⟨?_,by rw [e];exact s⟩,e.symm,?_⟩
  · simp only [length_append];unfold x;omega
  intro q b f
  by_cases l : q<x.length
  · exact ⟨by omega,by omega⟩
  rcases (u.cut).limit n (f.right (by unfold x at *;omega)) with h|h
  · unfold x;omega
  · rcases h.2 with a|⟨a,rfl⟩
    · unfold x;omega
    · exact ⟨by unfold x;omega,fun _ => Fin.le_refl _⟩

end Nonchalant
