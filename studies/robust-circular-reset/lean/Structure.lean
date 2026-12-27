import Ladders

namespace Circular
open Cmd

/-!
  Sufficiency by two explicit ladders. A missing b delays the upper
  triggers by one period from the affected rung onward. A missing a
  instead brings a shifted copy of each later rung into place.
-/

theorem incur_hit {d t i : Nat} (hg : (t+i) % (d+1) = 1) :
    (t+(d+i)) % (d+1) = 0 := by
  rw [show t+(d+i) = t+i+d by omega, ← Nat.mod_add_mod, hg,
    Nat.add_comm 1, Nat.mod_self]

theorem good_cons {d t : Nat} {s : List Nat} (hg : Good d s) :
    Good d (t :: s) := by
  unfold Good at *
  rw [hits, hits]
  have := tick_ge d 0 t (hits d 0 s)
  rw [tick]
  split
  · rename_i hp
    have hu := trigger_step (incur_hit hp) hg
    omega
  · omega

theorem shifted_ladder {d k : Nat} {s : List Nat} (hd : 2 ≤ d) (hs : Ordered s)
    (hc : Core d s) (hk : 1 ≤ k) (hle : k ≤ d*d+1) :
    d+1 ≤ hits d 0 (s.map (cut k)) := by
  apply ladder (f := fun i => i*d) (cut_ordered hs k)
  · intro i j hij _
    exact Nat.mul_lt_mul_of_pos_right hij (by omega)
  intro i hi
  refine ⟨?_, trigger_mod d i⟩
  by_cases hp : i*d < k ∧ i < d
  · exact List.mem_map.mpr ⟨_, hc.1 i hp.2, ite_eq_left hp.1⟩
  · have hi' : 1 ≤ i := by
      by_cases h : i = 0
      · rw [h, Nat.zero_mul] at hp; omega
      · omega
    have hk' : k ≤ i*d+1 := by
      by_cases h : i = d
      · rw [h]; exact hle
      · omega
    exact List.mem_map.mpr ⟨_, hc.2 i hi' (by omega), by rw [cut, ite_eq_right (by omega)]; omega⟩

theorem clean_cut {d k : Nat} {s : List Nat} (hs : Ordered s) (hc : Clean d s) (hk : 1 ≤ k) :
    hits d 1 (s.map (cut k)) ≤ 1 := by
  induction s with
  | nil => rw [List.map_nil, hits]; omega
  | cons t s ih =>
    obtain ⟨hb, ho⟩ := ordered_cons.mp hs
    have hct := hc _ List.mem_cons_self
    have hcs : Clean d s := fun v hv => hc v (List.mem_cons_of_mem _ hv)
    have hn := ih ho hcs
    rw [List.map_cons, hits, tick]
    split
    · rename_i he
      by_cases ht : t < k
      · have hh : hits d 1 (s.map (cut k)) = 0 := by
          apply no_hit
          intro u hu
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
          have := hb v hv
          rw [cut, ite_eq_left (by omega)]
          exact hcs v hv
        omega
      · by_cases h : hits d 1 (s.map (cut k)) = 1
        · rw [h, cut, ite_eq_right ht] at he
          rw [Nat.sub_add_cancel (by omega)] at he
          exact False.elim (hct he)
        · omega
    · omega

theorem late_cut {d k : Nat} {s : List Nat} (hd : 2 ≤ d) (hs : Ordered s)
    (hc : Core d s) (hn : Clean d s) (hk : d*d+1 < k) : Good d (s.map (cut k)) := by
  induction s with
  | nil => exact False.elim (List.not_mem_nil (hc.1 0 (by omega)))
  | cons t s ih =>
    obtain ⟨hb, ho⟩ := ordered_cons.mp hs
    by_cases ht : t < k
    · have he : (t :: s).map (cut k) = t :: s := by
        apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
        intro v hv
        have hv' : v ≤ t := by
          rcases List.mem_cons.mp hv with rfl | hh
          · omega
          · exact hb _ hh
        exact ite_eq_left (by omega : v < k)
      rw [he, Good, no_hit hn, Nat.add_zero]
      apply ladder (f := fun i => i*d) hs
      · exact fun _ _ hij _ => Nat.mul_lt_mul_of_pos_right hij (by omega)
      · exact fun i hi => ⟨hc.1 i hi, trigger_mod d i⟩
    · rw [List.map_cons]
      apply good_cons
      apply ih ho _ (fun v hv => hn v (List.mem_cons_of_mem _ hv))
      constructor
      · intro i hi
        have := Nat.mul_le_mul_right d (show i ≤ d by omega)
        exact (List.mem_cons.mp (hc.1 i hi)).resolve_left (by omega)
      · intro i hi hid
        have := Nat.mul_le_mul_right d hid
        exact (List.mem_cons.mp (hc.2 i hi hid)).resolve_left (by omega)

theorem cut_success {d k : Nat} {s : List Nat} (hd : 2 ≤ d) (hs : Ordered s)
    (hc : Core d s) (hn : Clean d s) (hk : 1 ≤ k) : Good d (s.map (cut k)) := by
  by_cases h : k ≤ d*d+1
  · have hu := shifted_ladder hd hs hc hk h
    have hl := clean_cut hs hn hk
    unfold Good; omega
  · exact late_cut hd hs hc hn (by omega)

theorem detour {d t : Nat} {s v : List Nat} (hd : 2 ≤ d) (hs : Ordered v)
    (hc : Core d s) (hn : Clean d v) (hp : ∀ u, u ∈ s → u ≠ t → u ∈ v) : Good d v := by
  let f := fun i => if i*d < t then i*d else i*d+(d+1)
  rw [Good, no_hit hn, Nat.add_zero]
  apply ladder (f := f) hs
  · intro i j hij _
    have := Nat.mul_lt_mul_of_pos_right hij (show 0 < d by omega)
    unfold f; split <;> split <;> omega
  · intro i hi
    unfold f
    split
    · rename_i h
      exact ⟨hp _ (hc.1 i hi) (by omega), trigger_mod d i⟩
    · rename_i h
      refine ⟨hp _ ?_ (by omega), ?_⟩
      · have := hc.2 (i+1) (by omega) (by omega)
        rw [Nat.succ_mul] at this
        rw [show i*d+(d+1) = i*d+d+1 by omega]
        exact this
      · rw [show i*d+(d+1)+i = i*d+i+(d+1) by omega, Nat.add_mod_right, trigger_mod]

theorem robust_of_pattern {d : Nat} {w : Word} (hd : 2 ≤ d) (h : Pattern d w) :
    Robust d w := by
  obtain ⟨hc, hn⟩ := h
  constructor
  · rw [reset_iff hd]
    exact detour (t := 0) hd (slots_ordered w) hc hn (fun _ hu _ => hu)
  intro p c q he
  subst w
  rw [reset_iff hd]
  cases c with
  | a =>
    rw [cut_slots]
    exact cut_success hd (slots_ordered _) hc hn (by omega)
  | b =>
    obtain ⟨l, r, h1, h2⟩ := drop_slot p q
    apply detour (t := turns q) hd (slots_ordered _) hc
    · intro u hu
      apply hn
      rw [h2, List.mem_append] at hu
      rw [h1, List.mem_append, List.mem_cons]
      exact hu.imp_right Or.inr
    · intro u hu hne
      rw [h1, List.mem_append, List.mem_cons] at hu
      rw [h2, List.mem_append]
      exact hu.imp_right (fun h => h.resolve_left hne)

/-- An exact description with unbounded multiplicity of b. -/
theorem window {d : Nat} (hd : 2 ≤ d) {w : Word} (ha : turns w ≤ d*d+d) :
    Robust d w ↔ Pattern d w :=
  ⟨fun h => ⟨h.core hd (by omega), h.clean hd ha⟩, robust_of_pattern hd⟩

/-!
  Equality in the b-budget has an independent global structure. Each
  occurrence must advance exactly one counter. Label it by the old height
  of that counter, and read the resulting ballot path from right to left.
-/

inductive Trace (d : Nat) : List Nat → Nat → Nat → Prop
  | empty : Trace d [] 0 0
  | up {s i j t} : Trace d s i j → i < d → (t+i) % (d+1) = 0 → Trace d (t::s) (i+1) j
  | down {s i j t} : Trace d s i j → j < i → (t+j) % (d+1) = 0 → Trace d (t::s) i (j+1)

theorem Trace.bounds {d i j : Nat} {s : List Nat} (h : Trace d s i j) :
    j ≤ i ∧ i ≤ d ∧ s.length = i+j := by
  induction h with
  | empty => simp
  | up _ _ _ ih => rw [List.length_cons]; omega
  | down _ _ _ ih => rw [List.length_cons]; omega

theorem off_phase {d t i j : Nat} (hj : j < i) (hi : i ≤ d)
    (hg : (t+j) % (d+1) = 0) : (t+i) % (d+1) ≠ 0 := by
  rw [show t+i = t+j+(i-j) by omega, ← Nat.mod_add_mod, hg, Nat.zero_add,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem Trace.values {d i j : Nat} {s : List Nat} (h : Trace d s i j) :
    hits d 0 s = i ∧ shadow d s = j := by
  induction h with
  | empty => exact ⟨rfl, rfl⟩
  | @up s i j t h hi hg ih =>
    have := h.bounds
    rw [hits, shadow, ih.1, ih.2, tick, ite_eq_left hg]
    by_cases he : j = i
    · subst j
      rw [tick, ite_eq_left hg]
      omega
    · have hn : (t+j) % (d+1) ≠ 0 := fun hj =>
        off_phase (by omega : j < i) (by omega) hj hg
      rw [tick, ite_eq_right hn]
      omega
  | down h hj hg ih =>
    rw [hits, shadow, ih.1, ih.2, tick, ite_eq_right (off_phase hj h.bounds.2.1 hg),
      tick, ite_eq_left hg]
    omega

theorem Trace.clean {d i j : Nat} {s : List Nat} (h : Trace d s i j) : Clean d s := by
  induction h with
  | empty => intro t ht; cases ht
  | up _ hi hg ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · intro he
      rw [← Nat.mod_add_mod, he, Nat.mod_eq_of_lt (by omega)] at hg
      omega
    · exact ih v hv
  | down h hj hg ih =>
    have := h.bounds
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · intro he
      rw [← Nat.mod_add_mod, he, Nat.mod_eq_of_lt (by omega)] at hg
      omega
    · exact ih v hv

theorem trace_saturated {d : Nat} {s : List Nat} (h : s.length = cost d s) :
    Trace d s (hits d 0 s) (shadow d s) := by
  induction s with
  | nil => exact Trace.empty
  | cons t s ih =>
    have hc := cost_step d t s (shadow_budget d s).1
    have hb : cost d s ≤ s.length := (shadow_budget d s).2
    rw [List.length_cons] at h
    have hs := ih (by omega)
    have := hs.bounds
    have he : cost d (t::s) = cost d s+1 := by omega
    unfold cost at he
    rw [hits, shadow] at he ⊢
    by_cases hi : (t+hits d 0 s) % (d+1) = 0 ∧ hits d 0 s < d
    · have hu : tick d 0 t (hits d 0 s) = hits d 0 s+1 := ite_eq_left hi.1
      rw [hu] at he ⊢
      have hh := tick_ge d 0 t (shadow d s)
      have h' : min (hits d 0 s) (tick d 0 t (shadow d s)) = shadow d s := by omega
      rw [h']
      exact hs.up hi.2 hi.1
    · have hj : (t+shadow d s) % (d+1) = 0 ∧ shadow d s < hits d 0 s := by
        simp only [tick] at he
        split at he <;> split at he <;> omega
      have hn := off_phase hj.2 hs.bounds.2.1 hj.1
      rw [tick, ite_eq_right hn, tick, ite_eq_left hj.1, Nat.min_eq_right (by omega)]
      exact hs.down hj.2 hj.1

theorem Robust.trace {d : Nat} {w : Word} (h : Robust d w) (hd : 2 ≤ d)
    (hb : (slots w).length = 2*d) : Trace d (slots w) d d := by
  have hh := h.shadow_lower hd
  have := shadow_budget d (slots w)
  have htr := trace_saturated (d := d) (s := slots w) (by unfold cost; omega)
  have := htr.bounds
  rwa [show hits d 0 (slots w) = d by omega, show shadow d (slots w) = d by omega] at htr

theorem tick_mono {d p t i j : Nat} (h : i ≤ j) : tick d p t i ≤ tick d p t j := by
  by_cases he : i = j
  · subst i; omega
  · unfold tick; split <;> split <;> omega

theorem shadow_le_drop (d t : Nat) (l r : List Nat) :
    shadow d (l ++ t::r) ≤ hits d 0 (l ++ r) := by
  induction l with
  | nil => exact Nat.min_le_left _ _
  | cons v l ih =>
    rw [List.cons_append, List.cons_append, shadow, hits]
    exact Nat.le_trans (Nat.min_le_right _ _) (tick_mono ih)

/-!
  With the minimum number of b commands, an intermediate return
  to the diagonal exposes a fatal omission. Conversely, strict lead
  lets the shifted upper counter use all remaining down steps.
-/

/-- Before every positive slot the upper track must lead strictly.
    At slot zero no omitted a could yet affect the reverse scan. -/
def Lead (d : Nat) (s : List Nat) : Prop :=
  ∀ (l r : List Nat) (t : Nat), s = l ++ t :: r → 0 < t → shadow d r < hits d 0 r

theorem cut_fixed {s : List Nat} {k : Nat} (h : ∀ t, t ∈ s → t < k) :
    s.map (cut k) = s := by
  apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
  exact fun t ht => ite_eq_left (h t ht)

theorem Trace.shifted {d k i j : Nat} {s : List Nat} (h : Trace d s i j)
    (hs : Ordered s) (hl : Lead d s) (hk : 1 ≤ k) :
    (∀ t, t ∈ s → t < k) ∨ j+1 ≤ hits d 0 (s.map (cut k)) := by
  induction h with
  | empty => exact Or.inl (fun _ ht => by cases ht)
  | @up s i j t h _ _ ih =>
    obtain ⟨hb, ho⟩ := ordered_cons.mp hs
    by_cases ht : t < k
    · left
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ht
      · exact Nat.lt_of_le_of_lt (hb u hu) ht
    right
    rw [List.map_cons, hits]
    apply Nat.le_trans _ (tick_ge _ _ _ _)
    have hl' : Lead d s := fun l r v hv => hl (t::l) r v (congrArg (t::·) hv)
    rcases ih ho hl' with he | hh
    · have hlead := hl [] s t rfl (by omega)
      rw [cut_fixed he]
      have := h.values; omega
    · exact hh
  | @down s i j t h hj hg ih =>
    obtain ⟨hb, ho⟩ := ordered_cons.mp hs
    by_cases ht : t < k
    · left
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ht
      · exact Nat.lt_of_le_of_lt (hb u hu) ht
    right
    rw [List.map_cons, hits, cut, ite_eq_right ht]
    apply trigger_step
    · rw [show t-1+(j+1) = t+j by omega, hg]
    have hl' : Lead d s := fun l r v hv => hl (t::l) r v (congrArg (t::·) hv)
    rcases ih ho hl' with he | hh
    · rw [cut_fixed he, h.values.1]; omega
    · exact hh

theorem robust_of_trace {d : Nat} {w : Word} (hd : 2 ≤ d)
    (h : Trace d (slots w) d d) (hl : Lead d (slots w)) : Robust d w := by
  have hu := h.values
  have hg : Good d (slots w) := by rw [Good, no_hit h.clean, hu.1, Nat.add_zero]; omega
  refine ⟨(reset_iff hd w).mpr hg, ?_⟩
  intro p c q he
  rw [reset_iff hd]
  cases c with
  | a =>
    rw [cut_slots, ← he]
    rcases h.shifted (slots_ordered _) hl (show 1 ≤ turns q + 1 by omega) with hf | hs
    · rw [cut_fixed hf]; exact hg
    · have := clean_cut (slots_ordered _) h.clean (show 1 ≤ turns q + 1 by omega)
      unfold Good; omega
  | b =>
    obtain ⟨l, r, h1, h2⟩ := drop_slot p q
    rw [← he] at h1
    have hn : Clean d (l ++ r) := by
      intro u hu'
      apply h.clean
      rw [h1, List.mem_append, List.mem_cons]
      exact (List.mem_append.mp hu').imp_right Or.inr
    have := shadow_le_drop d (turns q) l r
    rw [← h1, hu.2] at this
    rw [h2, Good, no_hit hn, Nat.add_zero]
    exact this

theorem frozen {d t i j : Nat} (ht : 0 < t) (hi : i ≤ j) (hj : j < d)
    (hg : (t+j) % (d+1) = 0) : tick d 0 (t-1) i = i := by
  have hn : (t-1+i) % (d+1) ≠ 0 := by
    intro h
    rw [show t+j = t-1+i+(j+1-i) by omega, ← Nat.mod_add_mod, h,
      Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hg
    omega
  exact ite_eq_right hn

theorem diagonal_before {d i t : Nat} {s : List Nat} (h : Trace d s i i)
    (hs : Ordered (t :: s)) (ht : (t+i) % (d+1) = 0) :
    ∀ u, u ∈ s → u < t := by
  have hb := (ordered_cons.mp hs).1
  cases s with
  | nil => intro u hu; cases hu
  | cons v s =>
    have hv := hb v List.mem_cons_self
    have hv' : v < t := by
      by_cases he : v = t
      · subst v
        cases h with
        | up h _ _ => have := h.bounds; omega
        | down h _ hg => exact False.elim (off_phase (Nat.lt_succ_self _) h.bounds.2.1 hg ht)
      · omega
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hv'
    · exact Nat.lt_of_le_of_lt ((ordered_cons.mp (ordered_cons.mp hs).2).1 u hu) hv'

theorem frozen_suffix {d t i j : Nat} {l r : List Nat}
    (h : Trace d (l ++ t :: r) i j) (hs : Ordered (l ++ t :: r))
    (ht : 0 < t) (he : shadow d r = hits d 0 r) :
    hits d 0 ((l ++ t :: r).map (cut t)) = hits d 0 r ∧ hits d 0 r ≤ j ∧ hits d 0 r < d := by
  induction l generalizing i j with
  | nil =>
    rw [List.nil_append] at h hs ⊢
    cases h with
    | @up _ i j _ h hi hg =>
      have hv := h.values
      have hij : j = i := by omega
      subst j
      rw [List.map_cons, cut_fixed (diagonal_before h hs hg), hits, hv.1,
        cut, ite_eq_right (by omega), frozen ht (Nat.le_refl _) hi hg]
      omega
    | down h hj _ => have := h.values; omega
  | cons v l ih =>
    rw [List.cons_append] at h hs ⊢
    obtain ⟨hb, ho⟩ := ordered_cons.mp hs
    have htv := hb t (List.mem_append.mpr (.inr List.mem_cons_self))
    rw [List.map_cons, hits, cut, ite_eq_right (by omega)]
    cases h with
    | up h hi hg =>
      obtain ⟨hh, hj, hr⟩ := ih h ho
      have := h.bounds
      rw [hh, frozen (by omega) (by omega) hi hg]
      omega
    | down h hj hg =>
      obtain ⟨hh, hi, hr⟩ := ih h ho
      have := h.bounds
      rw [hh, frozen (by omega) hi (by omega) hg]
      omega

theorem Robust.lead {d : Nat} {w : Word} (h : Robust d w) (hd : 2 ≤ d)
    (hb : (slots w).length = 2*d) : Lead d (slots w) := by
  intro l r t he ht
  by_cases hh : shadow d r < hits d 0 r
  · exact hh
  have hn := (shadow_budget d r).1
  have htr := h.trace hd hb
  have hs := slots_ordered w
  rw [he] at htr hs
  obtain ⟨hf, _, hu⟩ := frozen_suffix htr hs ht (by omega)
  rw [← he] at hf
  have ht' := slots_bounded w t (by rw [he]; exact List.mem_append.mpr (.inr List.mem_cons_self))
  have hg := h.cut_good hd t ht ht'
  unfold Good at hg
  omega

/-- Global classification at the minimum b-budget, with arbitrarily
    many rotations. The ballot path is strict between its endpoints. -/
theorem minimal_slots_iff {d : Nat} (hd : 2 ≤ d) (w : Word) :
    Robust d w ∧ (slots w).length = 2*d ↔ Trace d (slots w) d d ∧ Lead d (slots w) := by
  constructor
  · exact fun ⟨h, hb⟩ => ⟨h.trace hd hb, h.lead hd hb⟩
  · exact fun ⟨h, hl⟩ => ⟨robust_of_trace hd h hl, by have := h.bounds; omega⟩

/-- The extra endpoint in the length window comes from the b-budget.
    A word there with the maximum possible number of rotations has
    exactly 2*d collapses and hence automatically has clean residues. -/
theorem short_window {d : Nat} (hd : 2 ≤ d) {w : Word}
    (hw : w.length ≤ (d+1)*(d+1)+d) : Robust d w ↔ Pattern d w := by
  refine ⟨?_, robust_of_pattern hd⟩
  intro h
  have := h.slots_lower hd
  rw [length_eq, Nat.succ_mul, Nat.mul_succ] at hw
  refine ⟨h.core hd (by omega), ?_⟩
  by_cases ha : turns w ≤ d*d+d
  · exact h.clean hd ha
  · exact (h.trace hd (by omega)).clean

end Circular
