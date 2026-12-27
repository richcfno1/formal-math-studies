import Signatures

namespace Circular
open Cmd

/-!
  Recover the word-level insertion description. A forced slot of
  multiplicity one in the template can be matched to any copy in the
  same slot of the enlarged word.
-/

theorem saturated_subset {s l : List Nat} (hn : l.Nodup) (hs : l ⊆ s)
    (he : s.length = l.length) : s.Nodup ∧ s ⊆ l := by
  induction s generalizing l with
  | nil => exact ⟨List.Pairwise.nil, fun {_} h => by cases h⟩
  | cons t s ih =>
    rw [List.length_cons] at he
    have ht : t ∈ l := by
      apply Classical.byContradiction
      intro h
      have h' : l ⊆ s := fun {u} hu =>
        (List.mem_cons.mp (hs hu)).resolve_left (fun e => h (e ▸ hu))
      have := hn.length_le_of_subset h'
      omega
    have hne : t ∉ s := by
      intro h
      have h' : l ⊆ s := by
        intro u hu
        rcases List.mem_cons.mp (hs hu) with rfl | hh
        · exact h
        · exact hh
      have := hn.length_le_of_subset h'
      omega
    have hsub : l.erase t ⊆ s := by
      intro u hu
      rcases List.mem_cons.mp (hs (List.erase_subset hu)) with rfl | hh
      · exact False.elim (hn.not_mem_erase hu)
      · exact hh
    obtain ⟨hnd, hinc⟩ := ih (hn.erase t) hsub (by rw [List.length_erase_of_mem ht]; omega)
    refine ⟨List.nodup_cons.mpr ⟨hne, hnd⟩, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hh
    · exact ht
    · exact List.erase_subset (hinc hh)

theorem optimum_slots {d : Nat} (hd : 2 ≤ d) :
    (slots (optimum d)).Nodup ∧ slots (optimum d) ⊆ rungs d := by
  obtain ⟨_, hb, hc⟩ := optimum_profile hd
  exact saturated_subset (rungs_distinct hd) (core_iff_subset.mp hc) (hb.trans (rungs_length _).symm)

theorem embed_slots {v w : Word} (ha : turns v = turns w) (hn : (slots v).Nodup)
    (hs : slots v ⊆ slots w) : v.Sublist w := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => exact List.Sublist.slnil
    | cons c v =>
      cases c with
      | a => rw [turns, turns] at ha; omega
      | b => exact False.elim (List.not_mem_nil (hs List.mem_cons_self))
  | cons c w ih =>
    cases v with
    | nil => exact List.nil_sublist _
    | cons e v =>
      cases e <;> cases c
      · rw [turns, turns] at ha
        exact List.Sublist.cons_cons a (ih (by omega) hn hs)
      · rw [turns, turns] at ha
        apply List.Sublist.cons b
        apply ih (by rw [turns, ha]) hn
        intro t ht
        have := slots_bounded v t ht
        exact (List.mem_cons.mp (hs ht)).resolve_left (by omega)
      · rw [turns, turns] at ha
        have := slots_bounded w (turns v) (hs List.mem_cons_self)
        omega
      · rw [turns, turns] at ha
        obtain ⟨hne, hnd⟩ := List.nodup_cons.mp hn
        apply List.Sublist.cons_cons b
        apply ih ha hnd
        intro t ht
        apply (List.mem_cons.mp (hs (List.mem_cons_of_mem _ ht))).resolve_left
        intro e
        rw [e, ← ha] at ht
        exact hne ht

theorem turns_sublist {v w : Word} (hs : v.Sublist w) : turns v ≤ turns w := by
  induction hs with
  | slnil => omega
  | cons c _ ih => cases c <;> rw [turns] <;> omega
  | cons_cons c _ ih => cases c <;> rw [turns, turns] <;> omega

theorem slots_sublist {v w : Word} (hs : v.Sublist w) (ha : turns v = turns w) :
    slots v ⊆ slots w := by
  induction hs with
  | slnil => exact fun {_} h => h
  | cons c h ih =>
    cases c with
    | a => rw [turns] at ha; have := turns_sublist h; omega
    | b => exact fun {_} ht => List.mem_cons_of_mem _ (ih ha ht)
  | cons_cons c _ ih =>
    cases c with
    | a => rw [turns, turns] at ha; exact ih (by omega)
    | b =>
      rw [turns, turns] at ha
      rw [slots, slots, ha]
      exact fun {_} ht => List.mem_cons.mpr ((List.mem_cons.mp ht).imp_right (fun h => ih ha h))

theorem inflation_iff {d : Nat} {w : Word} (hd : 2 ≤ d) (hw : w.length ≤ (d+1)*(d+1)+d) :
    Robust d w ↔ Clean d (slots w) ∧
    ∃ j, turns w = j + (d*d+1) ∧ (List.replicate j a ++ optimum d).Sublist w := by
  have h := optimum_profile hd
  constructor
  · intro hr
    have hn := (short_window hd hw).mp hr
    have := hr.turns_lower hd
    refine ⟨hn.2, turns w - (d*d+1), by omega, ?_⟩
    apply embed_slots
    · rw [(block _ _).1, h.1]; omega
    · rw [(block _ _).2]; exact (optimum_slots hd).1
    · rw [(block _ _).2]
      exact fun {_} ht => core_iff_subset.mp hn.1 ((optimum_slots hd).2 ht)
  · rintro ⟨hc, j, ha, hs⟩
    apply robust_of_pattern hd
    have he := slots_sublist hs (by rw [(block _ _).1, h.1, ha])
    rw [(block _ _).2] at he
    exact ⟨core_iff_subset.mpr (fun {_} ht => he (core_iff_subset.mp h.2.2 ht)), hc⟩

theorem one_extra {v w : Word} (hs : v.Sublist w) (ha : turns v = turns w)
    (hl : w.length = v.length+1) : ∃ p q : Word, v = p ++ q ∧ w = p ++ b::q := by
  induction hs with
  | slnil => simp at hl
  | cons c h _ =>
    rw [List.length_cons] at hl
    have he := h.eq_of_length (Nat.succ.inj hl).symm
    cases c with
    | a => rw [turns, he] at ha; omega
    | b => exact ⟨[], _, he, rfl⟩
  | cons_cons c _ ih =>
    rw [List.length_cons, List.length_cons] at hl
    have hh := ih (by cases c <;> rw [turns, turns] at ha <;> omega) (by omega)
    obtain ⟨p,q,hp,hq⟩ := hh
    exact ⟨c::p, q, congrArg (c::·) hp, congrArg (c::·) hq⟩

theorem next_iff {d : Nat} {w : Word} (hd : 2 ≤ d) (hw : w.length = (d+1)*(d+1)+1) :
    Robust d w ↔ w = a :: optimum d ∨
    ∃ p q : Word, optimum d = p ++ q ∧ w = p ++ b::q ∧ turns q % (d+1) ≠ 1 := by
  have hl := optimum_length hd
  have h := optimum_profile hd
  constructor
  · intro hr
    obtain ⟨hc,j,ha,hs⟩ := (inflation_iff hd (by omega : w.length ≤ (d+1)*(d+1)+d)).mp hr
    have hs' := hs.length_le
    rw [List.length_append, List.length_replicate] at hs'
    by_cases he : j = 1
    · subst j
      exact Or.inl (hs.eq_of_length (by rw [List.length_append, List.length_replicate]; omega)).symm
    · rw [show j = 0 by omega, List.replicate_zero, List.nil_append] at hs
      obtain ⟨p,q,hp,hq⟩ := one_extra hs (by rw [h.1]; omega) (by omega)
      refine Or.inr ⟨p,q,hp,hq,hc _ ?_⟩
      obtain ⟨l,r,h1,_⟩ := drop_slot p q
      rw [hq, h1]
      exact List.mem_append.mpr (.inr List.mem_cons_self)
  · rintro (rfl | ⟨p,q,hp,rfl,hn⟩)
    · exact robust_of_pattern hd ⟨h.2.2, fun t ht => rungs_clean hd t ((optimum_slots hd).2 ht)⟩
    · obtain ⟨l,r,h1,h2⟩ := drop_slot p q
      apply robust_of_pattern hd
      constructor
      · rw [core_iff_subset, h1]
        intro t ht
        have := core_iff_subset.mp h.2.2 ht
        rw [hp, h2, List.mem_append] at this
        rw [List.mem_append, List.mem_cons]
        exact this.imp_right Or.inr
      · intro t ht
        rw [h1, List.mem_append, List.mem_cons] at ht
        by_cases he : t = turns q
        · rw [he]; exact hn
        · apply rungs_clean hd
          apply (optimum_slots hd).2
          rw [hp, h2, List.mem_append]
          exact ht.imp_right (fun h' => h'.resolve_left he)

theorem Reset.cons {d : Nat} {w : Word} (h : Reset d w) (hd : 2 ≤ d) (c : Cmd) :
    Reset d (c::w) := by
  rw [reset_iff hd] at h ⊢
  cases c with
  | a => exact h
  | b => exact good_cons h

theorem Robust.cons {d : Nat} {w : Word} (h : Robust d w) (hd : 2 ≤ d) (c : Cmd) :
    Robust d (c::w) := by
  refine ⟨h.1.cons hd c, ?_⟩
  intro p u q he
  cases p with
  | nil =>
    have := (List.cons.inj he).2
    rw [List.nil_append, ← this]
    exact h.1
  | cons v p => exact (h.2 p u q (List.cons.inj he).2).cons hd v

/-- Both the rotation and total-length windows for the exact pattern
    fail one unit further out. -/
theorem window_sharp {d : Nat} (hd : 2 ≤ d) :
    ∃ w : Word, Robust d w ∧ turns w = d*d+d+1 ∧
      w.length = (d+1)*(d+1)+(d+1) ∧ ¬ Clean d (slots w) := by
  let v := List.replicate d a ++ optimum d
  have hv : Robust d v := by
    apply robust_of_pattern hd
    unfold v Pattern
    rw [(block _ _).2]
    exact ⟨(optimum_profile hd).2.2, fun t ht => rungs_clean hd t ((optimum_slots hd).2 ht)⟩
  have ha : turns v = d*d+d+1 := by
    unfold v; rw [(block _ _).1, (optimum_profile hd).1]; omega
  refine ⟨b::v, hv.cons hd b, ha, ?_, ?_⟩
  · unfold v; rw [List.length_cons, List.length_append, List.length_replicate, optimum_length hd]
    omega
  · intro hc
    apply hc _ List.mem_cons_self
    rw [ha, mod_succ hd, ← Nat.mul_succ, Nat.mul_mod_left]

theorem shift_head {d : Nat} {w : Word} (hd : 2 ≤ d)
    (h : Robust d (b :: w)) (hb : (slots (b :: w)).length = 2*d) (ht : 0 < turns w) :
    Robust d (b :: (List.replicate (d+1) a ++ w)) := by
  obtain ⟨htr,hld⟩ := (minimal_slots_iff hd _).mp ⟨h,hb⟩
  rw [slots] at htr hld
  apply robust_of_trace hd
  · rw [slots, (block _ _).1, (block _ _).2]
    cases htr with
    | up h' hi hg =>
      exact h'.up hi (by rw [Nat.add_assoc, Nat.add_mod_left, hg])
    | down h' hj hg =>
      exact h'.down hj (by rw [Nat.add_assoc, Nat.add_mod_left, hg])
  · rw [slots, (block _ _).1, (block _ _).2]
    intro l r t he hp
    cases l with
    | nil =>
      have hr := (List.cons.inj he).2
      rw [← hr]
      exact hld [] _ _ rfl ht
    | cons v l =>
      exact hld (turns w :: l) r t (congrArg (turns w::·) (List.cons.inj he).2) hp

/-- Even the core alone need not persist past its extra rotation. -/
theorem core_sharp {d : Nat} (hd : 2 ≤ d) :
    ∃ w : Word, Robust d w ∧ turns w = d*d+d+2 ∧
      (slots w).length = 2*d ∧ ¬ Core d (slots w) := by
  let v := List.replicate d a ++ b :: middle d (d-2)
  have hv : optimum d = b :: v := rfl
  obtain ⟨ha, hb, _⟩ := optimum_profile hd
  have hn := (optimum_slots hd).1
  rw [hv, turns] at ha
  rw [hv, slots, List.length_cons] at hb
  rw [hv, slots, List.nodup_cons] at hn
  refine ⟨b :: (List.replicate (d+1) a ++ v),
    shift_head hd (optimum_robust hd) (optimum_profile hd).2.1 (by omega), ?_, ?_, ?_⟩
  · rw [turns, (block _ _).1, ha]; omega
  · rw [slots, (block _ _).2, List.length_cons, hb]
  · intro hc
    have h := hc.2 d (by omega) (Nat.le_refl _)
    rw [slots, (block _ _).1, (block _ _).2, List.mem_cons] at h
    exact hn.1 (by rw [ha]; exact h.resolve_left (by omega))

/-! Literal checks of the convention and both counting regimes. -/

/-- The ordinary three-state reset word is vulnerable to an omission. -/
theorem ordinary_only : Reset 2 [b,a,a,b] ∧ ¬ Robust 2 [b,a,a,b] := by
  constructor
  · rw [reset_iff (by decide)]
    unfold Good
    decide
  · intro h
    have := h.length_lower (by decide)
    simp at this

/-- The second four-state signature has a representative with six
    collapse commands and twenty letters, beyond the short window. -/
theorem second_signature :
    let w := [b,a,a,a,b,a,a,a,b,a,a,b,a,a,a,b,a,a,a,b]
    Robust 3 w ∧ (slots w).length = 2*3 ∧ signature 3 w ≠ signature 3 (optimum 3) := by
  intro w
  constructor
  · have h : Ballot [2,1,0,2,1,0] 2 3 :=
      ((((Ballot.start.up (by decide)).up (by decide)).down
        (by decide)).down (by decide)).down (by decide)
    exact ((signature_iff (by decide : 2 ≤ 3) w).mpr ⟨by unfold w; decide,h⟩).1
  · unfold w; decide

theorem four_state_count : (solutions 3 3).length = 176 := by
  rw [(exact_count (by decide : 2 ≤ 3) (by decide : 3 ≤ 3)).2.2]
  simp [partialRow, binom]

end Circular
