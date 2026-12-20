import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find

namespace Pyramid
noncomputable section
open scoped Classical

set_option maxHeartbeats 1000000

abbrev Cell := ℕ × ℕ
abbrev Board := Finset Cell

def level (p : Cell) := p.1 + p.2

def Arc (p q : Cell) : Prop :=
  q = (p.1+1,p.2) ∨ q = (p.1,p.2+1)

def Source (D : Board) (p : Cell) : Prop :=
  p ∈ D ∧ ∀ u ∈ D, ¬ Arc u p

def Legal (D : Board) (l : List Cell) : Prop :=
  l ≠ [] ∧ l.IsChain Arc ∧ (∀ p ∈ l, p ∈ D) ∧
    ∀ p ∈ l, ∀ u ∈ D, Arc u p → u ∈ l

def Move (D E : Board) := ∃ l, Legal D l ∧ E = D \ l.toFinset

inductive Strip : Board → Cell → Board → Prop where
  | stop {D p} : Source D p → Strip D p (D.erase p)
  | step {D p q E} : Source D p → Arc p q → Strip (D.erase p) q E → Strip D p E

variable {D E : Board} {p q : Cell} {l : List Cell}

theorem arc_level (h : Arc p q) : level q = level p + 1 := by
  rcases h with rfl|rfl <;> simp [level] <;> omega

theorem path_level (h : (p::l).IsChain Arc) (h' : q ∈ l) : level p < level q := by
  induction l generalizing p with
  | nil => simp at h'
  | cons u l ih =>
    obtain ⟨ha,hc⟩ := List.isChain_cons_cons.mp h
    have a := arc_level ha
    rcases List.mem_cons.mp h' with rfl|hm
    · omega
    · have := ih hc hm; omega

theorem head_source (h : Legal D (p::l)) : Source D p := by
  refine ⟨h.2.2.1 p (by simp), fun u hu a => ?_⟩
  have b := arc_level a
  rcases List.mem_cons.mp (h.2.2.2 p (by simp) u hu a) with rfl|hm
  · omega
  · have := path_level h.2.1 hm; omega

theorem delete_cons (D : Board) (p : Cell) (l : List Cell) :
    D \ (p::l).toFinset = D.erase p \ l.toFinset := by
  ext x
  simp
  tauto

theorem to_strip (h : Legal D (p::l)) : Strip D p (D \ (p::l).toFinset) := by
  have hs := head_source h
  rw [delete_cons]
  induction l generalizing p D with
  | nil => simpa using Strip.stop hs
  | cons u l ih =>
    obtain ⟨ha,hc⟩ := List.isChain_cons_cons.mp h.2.1
    have tail : Legal (D.erase p) (u::l) := by
      refine ⟨by simp,hc,?_,?_⟩
      · intro q hq
        have hl := path_level h.2.1 hq
        exact Finset.mem_erase.mpr ⟨by rintro rfl; omega,h.2.2.1 q (List.mem_cons_of_mem _ hq)⟩
      · intro q hq v hv a
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
        exact (List.mem_cons.mp (h.2.2.2 q (List.mem_cons_of_mem _ hq) v hm a)).resolve_left hne
    apply Strip.step hs ha
    rw [delete_cons]
    exact ih tail (head_source tail)

theorem Strip.path (h : Strip D p E) : ∃ l, Legal D (p::l) ∧ E = D \ (p::l).toFinset := by
  induction h with
  | @stop D p hp =>
    refine ⟨[],⟨by simp,by simp,by simpa using hp.1,?_⟩,by rw [delete_cons]; simp⟩
    intro q hq u hu a
    simp at hq; subst q
    exact (hp.2 u hu a).elim
  | @step D p q E hp a _ ih =>
    obtain ⟨l,hl,he⟩ := ih
    refine ⟨q::l,⟨by simp,List.isChain_cons_cons.mpr ⟨a,hl.2.1⟩,?_,?_⟩,by rw [delete_cons,he]⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|h
      · exact hp.1
      · exact (Finset.mem_erase.mp (hl.2.2.1 u h)).2
    · intro u hu v hv hvu
      rcases List.mem_cons.mp hu with rfl|h
      · exact (hp.2 v hv hvu).elim
      by_cases e : v=p
      · simp [e]
      exact List.mem_cons_of_mem _ (hl.2.2.2 u h v (Finset.mem_erase.mpr ⟨e,hv⟩) hvu)

theorem move_iff : Move D E ↔ ∃ p, Strip D p E := by
  constructor
  · rintro ⟨_|⟨p,l⟩,h,rfl⟩
    · exact (h.1 rfl).elim
    · exact ⟨p,to_strip h⟩
  · rintro ⟨p,h⟩; obtain ⟨l,hl,he⟩ := h.path; exact ⟨_,hl,he⟩

theorem Move.sub (h : Move D E) : E ⊂ D := by
  obtain ⟨l,hl,rfl⟩ := h
  cases l with
  | nil => exact (hl.1 rfl).elim
  | cons p l =>
    rw [delete_cons]
    exact Finset.ssubset_of_subset_of_ssubset Finset.sdiff_subset
      (Finset.erase_ssubset (head_source hl).1)

def options (D : Board) := D.powerset.filter (Move D)

theorem mem_options : E ∈ options D ↔ Move D E := by
  rw [options,Finset.mem_filter,Finset.mem_powerset]
  exact ⟨And.right,fun h => ⟨h.sub.1,h⟩⟩

theorem excluded (s : Finset ℕ) : ∃ n, n ∉ s := by
  by_cases h : s.Nonempty
  · exact ⟨s.max' h+1,fun hm => Nat.not_succ_le_self _ (Finset.le_max' _ _ hm)⟩
  · exact ⟨0,fun hm => h ⟨_,hm⟩⟩

def mex (s : Finset ℕ) := Nat.find (excluded s)

def grundy (D : Board) : ℕ :=
  mex ((options D).attach.image fun E => grundy E.val)
termination_by D.card
decreasing_by
  exact Finset.card_lt_card (mem_options.mp E.property).sub

theorem grundy_eq (D : Board) :
    grundy D = mex ((options D).image grundy) := by
  rw [grundy]
  congr 1
  ext k
  simp

theorem grundy_ne (h : Move D E) : grundy D ≠ grundy E := by
  rw [grundy_eq D]
  intro he
  have a := Nat.find_spec (excluded ((options D).image grundy))
  apply a
  exact Finset.mem_image.mpr ⟨E,mem_options.mpr h,he.symm⟩

theorem option_of_lt {k : ℕ} (h : k < grundy D) : ∃ E, Move D E ∧ grundy E = k := by
  rw [grundy_eq] at h
  have a := Nat.find_min (excluded ((options D).image grundy)) h
  obtain ⟨E,hE,he⟩ := Finset.mem_image.mp (not_not.mp a)
  exact ⟨E,mem_options.mp hE,he⟩

end
end Pyramid
