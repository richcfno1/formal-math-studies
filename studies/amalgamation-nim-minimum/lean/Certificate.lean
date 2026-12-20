import Encoding

namespace Amalgamation
open Multiset
noncomputable section
open scoped Classical

variable {n : ℕ}

inductive Tree where
  | leaf
  | node (l : Tree) (z replies : ℕ) (r : Tree)

def contains (k : ℕ) : Tree → Bool
  | .leaf => false
  | .node l z _ r =>
    if k<z then contains k l else if z<k then contains k r else true

def covered (t : Tree) : List ℕ → ℕ → Bool
  | [], _ => true
  | j::js, rs =>
    match play j (rs%4096) with
    | none => false
    | some k => contains k t && covered t js (rs/4096)

def check (t : Tree) : Tree → Bool
  | .leaf => true
  | .node l z rs r =>
    decide (z < 32^15) && covered t (firsts z) rs && check t l && check t r

variable {t s : Tree} {j k rs : ℕ} {H : Pos} {js : List ℕ}

theorem access (good : check t s = true) (h : contains k s = true) :
    k < 32^15 ∧ ∃ rs, covered t (firsts k) rs = true := by
  induction s with
  | leaf => simp [contains] at h
  | node l z rs r ihl ihr =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at good
    rw [contains] at h
    split at h
    · exact ihl good.1.2 h
    split at h
    · exact ihr good.2 h
    have f : k=z := by omega
    exact f.symm ▸ And.intro good.1.1.1 (Exists.intro rs good.1.1.2)

theorem response (h : covered t js rs = true) (m : j ∈ js) :
    ∃ r k, play j r = some k ∧ contains k t = true := by
  induction js generalizing rs with
  | nil => simp at m
  | cons x xs ih =>
    rw [covered] at h
    split at h
    · contradiction
    rename_i k e
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,_,e,h.1⟩
    exact ih h.2 m

theorem sound (good : check t t = true) (hc : H.card<32) (h : contains (code H) t = true) :
    P H := by
  induction H using (measure rank).wf.induction with
  | h H ih =>
    obtain ⟨u,rs,g⟩ := access good h
    apply lose_iff.mpr
    intro J m
    obtain ⟨r,k,p,e⟩ := response g (first_complete m hc u)
    obtain ⟨Y,o,rfl⟩ := play_sound (m.card.trans_lt hc) p
    exact win_iff.mpr ⟨Y,o,ih Y (o.smaller.trans m.smaller)
      (o.card.trans (m.card) |>.trans_lt hc) e⟩

theorem win_sound (good : check t t = true) (hc : H.card<32)
    (h : covered t js rs = true) (m : code H ∈ js) : N H := by
  obtain ⟨r,k,p,e⟩ := response h m
  obtain ⟨Y,o,rfl⟩ := play_sound hc p
  exact win_iff.mpr ⟨Y,o,sound good (o.card.trans_lt hc) e⟩

-- Enumerate with the remaining coin budget, in lexicographic order d,c,b,a.
def others : List ℕ :=
  (List.range 8).flatMap fun d =>
    (List.range ((28-4*d)/3+1)).flatMap fun c =>
      (List.range ((28-4*d-3*c)/2+1)).flatMap fun b =>
        (List.range (28-4*d-3*c-2*b+1)).filterMap fun a =>
          if (a+c)%2=0 ∧ (a%2=1 ∨ b%2=1 ∨ c%2=1 ∨ d%2=1) ∧
              ¬ (a=3 ∧ b=3 ∧ c=5 ∧ d=1)
          then some (key a b c d) else none

theorem others_complete {a b c d : ℕ} (p : Premise a b c d)
    (u : (four a b c d).sum ≤ 28) (h : ¬(a=3 ∧ b=3 ∧ c=5 ∧ d=1)) :
    code (four a b c d) ∈ others := by
  rw [weight] at u
  refine List.mem_flatMap.mpr ⟨d,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨c,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_filterMap.mpr ⟨a,List.mem_range.mpr (by omega),?_⟩
  rw [ite_eq_left ⟨p.1,p.2,h⟩,code_four]

end
end Amalgamation
