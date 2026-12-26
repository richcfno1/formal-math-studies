import Structure

namespace Circular
open Cmd

/-!
  Finite compulsory and forbidden slot sets for the rotation window.
  Partial words of A turns see their intersections with [0,A].
-/

def rungs (d : Nat) : List Nat :=
  (List.range d).map (fun i => i*d) ++ (List.range d).map (fun i => (i+1)*d+1)

def banned (d : Nat) : List Nat := (List.range d).map (fun i => i*(d+1)+1)

theorem rungs_length (d : Nat) : (rungs d).length = 2*d := by
  simp only [rungs, List.length_append, List.length_map, List.length_range]
  omega

theorem rungs_mem {d t : Nat} :
    t ∈ rungs d ↔ (∃ i, i < d ∧ i*d = t) ∨ (∃ i, 1 ≤ i ∧ i ≤ d ∧ i*d+1 = t) := by
  simp only [rungs, List.mem_append, List.mem_map, List.mem_range]
  apply or_congr_right
  constructor
  · rintro ⟨i, hi, he⟩
    exact ⟨i+1, by omega, by omega, he⟩
  · rintro ⟨i, hi, hid, he⟩
    exact ⟨i-1, by omega, by rw [Nat.sub_add_cancel hi, he]⟩

theorem rungs_bounded (d : Nat) : Bounded (rungs d) (d*d+1) := by
  intro t ht
  rcases rungs_mem.mp ht with ⟨i, hi, rfl⟩ | ⟨i, _, hi, rfl⟩
  · have := Nat.mul_le_mul_right d (Nat.le_of_lt hi)
    omega
  · exact Nat.succ_le_succ (Nat.mul_le_mul_right d hi)

theorem core_iff_subset {d : Nat} {s : List Nat} : Core d s ↔ rungs d ⊆ s := by
  constructor
  · intro hc t ht
    rcases rungs_mem.mp ht with ⟨i, hi, rfl⟩ | ⟨i, hi, hid, rfl⟩
    · exact hc.1 i hi
    · exact hc.2 i hi hid
  · intro h
    exact ⟨fun i hi => h (rungs_mem.mpr (.inl ⟨i, hi, rfl⟩)),
      fun i hi hi' => h (rungs_mem.mpr (.inr ⟨i, hi, hi', rfl⟩))⟩

theorem nodup_map_of_inj {α β : Type} {s : List α} {f : α → β} (h : s.Nodup)
    (hi : ∀ x y, f x = f y → x = y) : (s.map f).Nodup :=
  List.Pairwise.map f (fun x y hne he => hne (hi x y he)) h

theorem rungs_distinct {d : Nat} (hd : 2 ≤ d) : (rungs d).Nodup := by
  rw [rungs, List.nodup_append]
  refine ⟨nodup_map_of_inj List.nodup_range (fun _ _ h =>
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) h), ?_, ?_⟩
  · apply nodup_map_of_inj List.nodup_range
    intro i j h
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < d)
      (show (i+1)*d = (j+1)*d by omega)
    omega
  · intro t ht v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
    intro he
    have := congrArg (· % d) he
    rw [Nat.mul_mod_left, ← Nat.mod_add_mod, Nat.mul_mod_left, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega)] at this
    omega

theorem rungs_clean {d : Nat} (hd : 2 ≤ d) : Clean d (rungs d) := by
  intro t ht h
  rcases rungs_mem.mp ht with ⟨i, hi, rfl⟩ | ⟨i, hi, hid, rfl⟩
  · have hm := trigger_mod d i
    rw [← Nat.mod_add_mod, h, Nat.mod_eq_of_lt (by omega)] at hm
    omega
  · have hm := trigger_mod d i
    rw [← Nat.mod_add_mod, (mod_succ hd _).mp h, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega)] at hm
    omega

theorem banned_distinct (d : Nat) : (banned d).Nodup := by
  apply nodup_map_of_inj List.nodup_range
  intro i j h
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d) (Nat.succ.inj h)

theorem banned_iff {d t : Nat} (hd : 2 ≤ d) (ht : t ≤ d*d+d) :
    t ∈ banned d ↔ t % (d+1) = 1 := by
  simp only [banned, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, _, rfl⟩
    rw [mod_succ hd, Nat.mul_mod_left]
  · intro h
    obtain ⟨i, hi⟩ := ((Nat.mod_eq_iff.mp h).resolve_left (by omega)).2
    rw [Nat.mul_comm] at hi
    refine ⟨i, ?_, hi.symm⟩
    by_cases he : i < d
    · exact he
    have := Nat.mul_le_mul_right (d+1) (show d ≤ i by omega)
    rw [Nat.mul_succ d d] at this
    omega

theorem banned_bounded (d : Nat) : Bounded (banned d) (d*d) := by
  intro t ht
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
  have hil := List.mem_range.mp hi
  have := Nat.mul_le_mul_right (d+1) (show i+1 ≤ d by omega)
  rw [Nat.succ_mul, Nat.mul_succ d] at this
  omega

def tally (s : List Nat) (A : Nat) := (s.filter (fun t => decide (t ≤ A))).length

theorem tally_full {s : List Nat} {A : Nat} (hb : Bounded s A) : tally s A = s.length := by
  rw [tally, List.filter_eq_self.mpr (fun t ht => decide_eq_true (hb _ ht))]

theorem tally_zero {s : List Nat} (hs : s.Nodup) :
    tally s 0 = if 0 ∈ s then 1 else 0 := by
  induction s with
  | nil => simp [tally]
  | cons t s ih =>
    obtain ⟨hn, hnd⟩ := List.nodup_cons.mp hs
    unfold tally at *
    simp only [List.filter_cons, decide_eq_true_eq, List.mem_cons]
    by_cases h : t = 0
    · subst t
      rw [ite_eq_left (Nat.le_refl _), List.length_cons, ih hnd, ite_eq_right hn,
        ite_eq_left (Or.inl rfl)]
    · simp only [ite_eq_right (by omega : ¬ t ≤ 0), ih hnd, or_iff_right (Ne.symm h)]

theorem tally_succ {s : List Nat} (hs : s.Nodup) (A : Nat) :
    tally s (A+1) = tally s A + if A+1 ∈ s then 1 else 0 := by
  induction s with
  | nil => simp [tally]
  | cons t s ih =>
    obtain ⟨hn, hnd⟩ := List.nodup_cons.mp hs
    unfold tally at *
    simp only [List.filter_cons, decide_eq_true_eq, List.mem_cons]
    by_cases h : t = A+1
    · subst t
      simp [ih hnd, hn, show ¬ A+1 ≤ A by omega]
    · simp only [or_iff_right (Ne.symm h)]
      by_cases ht : t ≤ A
      · rw [ite_eq_left (by omega : t ≤ A+1), ite_eq_left ht, List.length_cons, List.length_cons,
          ih hnd]
        omega
      · rw [ite_eq_right (by omega : ¬ t ≤ A+1), ite_eq_right ht, ih hnd]

def base (d A : Nat) := tally (rungs d) A

/-- Number of available slots, excluding the always available slot zero. -/
def room (d A : Nat) := A - tally (banned d) A

theorem base_zero {d : Nat} (hd : 2 ≤ d) : base d 0 = 1 := by
  have h : 0 ∈ rungs d := rungs_mem.mpr (.inl ⟨0, by omega, Nat.zero_mul _⟩)
  rw [base, tally_zero (rungs_distinct hd), ite_eq_left h]

theorem base_full {d A : Nat} (h : d*d+1 ≤ A) : base d A = 2*d := by
  rw [base, tally_full (fun t ht => Nat.le_trans (rungs_bounded d t ht) h), rungs_length]

theorem banned_le {d : Nat} (hd : 2 ≤ d) (A : Nat) : tally (banned d) A ≤ A := by
  induction A with
  | zero =>
    simp only [tally_zero (banned_distinct d), banned_iff hd (by omega : 0 ≤ d*d+d), Nat.zero_mod]
    decide
  | succ A ih => rw [tally_succ (banned_distinct d)]; split <;> omega

theorem room_succ {d A : Nat} (hd : 2 ≤ d) (ha : A+1 ≤ d*d+d) :
    room d (A+1) = room d A + if (A+1) % (d+1) = 1 then 0 else 1 := by
  have := banned_le hd A
  unfold room
  simp only [tally_succ (banned_distinct d), banned_iff hd ha]
  split <;> omega

theorem room_full {d A : Nat} (ha : d*d+1 ≤ A) : room d A = A-d := by
  rw [room, tally_full (fun t ht => Nat.le_trans (banned_bounded d t ht) (by omega))]
  simp only [banned, List.length_map, List.length_range]

/-!
  A duplicate-free enumerator of words realizing a truncated pattern.
  Recursion first fills the current slot minimally, then lists every
  solution with at least one more b there, when that slot is allowed.
-/

def Fits (d A : Nat) (w : Word) : Prop :=
  turns w = A ∧ Clean d (slots w) ∧ ∀ t, t ∈ rungs d → t ≤ A → t ∈ slots w

def Class (d A e : Nat) (w : Word) : Prop :=
  Fits d A w ∧ (slots w).length = base d A + e

def wrap (d t : Nat) (w : Word) : Word :=
  if t ∈ rungs d then b :: a :: w else a :: w

theorem Fits.lower {d A : Nat} {w : Word} (h : Fits d A w) (hd : 2 ≤ d) :
    base d A ≤ (slots w).length := by
  unfold base tally
  apply List.Nodup.length_le_of_subset
    (List.Nodup.sublist List.filter_sublist (rungs_distinct hd))
  intro t ht
  simp only [List.mem_filter, decide_eq_true_eq] at ht
  exact h.2.2 _ ht.1 ht.2

theorem Fits.extend {d A : Nat} {w : Word} (h : Fits d A w) (hd : 2 ≤ d) :
    Fits d (A+1) (Circular.wrap d (A+1) w) := by
  obtain ⟨ha, hc, hr⟩ := h
  unfold Circular.wrap
  split
  · rename_i ht
    simp only [Fits, turns, slots, ha]
    refine ⟨True.intro, ?_, ?_⟩
    · intro t hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact rungs_clean hd _ ht
      · exact hc t hm
    · intro t hm hle
      by_cases he : t = A+1
      · subst t; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hr _ hm (by omega))
  · rename_i hn
    refine ⟨by rw [turns, ha], hc, ?_⟩
    intro t hm hle
    have hne : t ≠ A+1 := by intro e; rw [e] at hm; exact hn hm
    exact hr _ hm (by omega)

theorem Fits.extra {d A : Nat} {w : Word} (h : Fits d A w) (hn : A % (d+1) ≠ 1) :
    Fits d A (b :: w) := by
  refine ⟨h.1, ?_, fun t ht hle => List.mem_cons_of_mem _ (h.2.2 t ht hle)⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · rw [h.1]; exact hn
  · exact h.2.1 t ht

theorem Fits.split {d A : Nat} {w : Word} (h : Fits d (A+1) w) :
    (∃ v, Fits d A v ∧ wrap d (A+1) v = w) ∨
    ((A+1) % (d+1) ≠ 1 ∧ ∃ v, Fits d (A+1) v ∧ b :: v = w) := by
  obtain ⟨ha, hc, hr⟩ := h
  cases w with
  | nil => rw [turns] at ha; omega
  | cons c w =>
    cases c with
    | a =>
      rw [turns] at ha
      have he : turns w = A := by omega
      have hn : A+1 ∉ rungs d := by
        intro ht
        have := slots_bounded w _ (hr _ ht (Nat.le_refl _))
        omega
      exact Or.inl ⟨w, ⟨he, hc, fun t ht hl => hr _ ht (by omega)⟩,
        by rw [wrap, ite_eq_right hn]⟩
    | b =>
      rw [turns] at ha
      simp only [slots, ha] at hc hr
      have hc' : Clean d (slots w) := fun t ht => hc t (List.mem_cons_of_mem _ ht)
      have hr' : ∀ t, t ∈ rungs d → t ≤ A → t ∈ slots w :=
        fun t ht hl => (List.mem_cons.mp (hr t ht (by omega))).resolve_left (by omega)
      by_cases htop : A+1 ∈ rungs d → A+1 ∈ slots w
      · refine Or.inr ⟨hc _ List.mem_cons_self, w, ⟨ha, hc', ?_⟩, rfl⟩
        intro t ht hl
        by_cases he : t = A+1
        · subst t; exact htop ht
        · exact hr' t ht (by omega)
      · have hrung : A+1 ∈ rungs d := Classical.byContradiction fun hn => htop (fun h => False.elim (hn h))
        cases w with
        | nil => rw [turns] at ha; omega
        | cons c w =>
          cases c with
          | a =>
            rw [turns] at ha
            exact Or.inl ⟨w, ⟨by omega, hc', hr'⟩, by rw [wrap, ite_eq_left hrung]⟩
          | b =>
            apply False.elim
            apply htop
            intro _
            rw [slots, ← ha, turns]
            exact List.mem_cons_self

theorem wrap_size {d A : Nat} (hd : 2 ≤ d) (w : Word) (e : Nat) :
    (slots (wrap d (A+1) w)).length = base d (A+1) + e ↔
      (slots w).length = base d A + e := by
  rw [wrap, base, base, tally_succ (rungs_distinct hd)]
  split <;> simp only [slots, List.length_cons] <;> omega

theorem wrap_disjoint {d A : Nat} {w : Word} (h : Fits d (A+1) w) (v : Word) :
    wrap d (A+1) v ≠ b :: w := by
  unfold wrap
  split
  · rename_i ht
    intro he
    have hw := h.2.2 _ ht (Nat.le_refl _)
    have he' := (List.cons.inj he).2
    have ha := h.1
    rw [← he', slots] at hw
    rw [← he', turns] at ha
    have := slots_bounded v _ hw
    omega
  · intro he; cases he

theorem class_succ {d A e : Nat} (hd : 2 ≤ d) (w : Word) :
    Class d (A+1) e w ↔
      (∃ v, Class d A e v ∧ wrap d (A+1) v = w) ∨
      ((A+1) % (d+1) ≠ 1 ∧ 0 < e ∧ ∃ v, Class d (A+1) (e-1) v ∧ b :: v = w) := by
  constructor
  · rintro ⟨h, hs⟩
    rcases h.split with ⟨v, hv, rfl⟩ | ⟨hn, v, hv, rfl⟩
    · exact Or.inl ⟨v, ⟨hv, (wrap_size hd v e).mp hs⟩, rfl⟩
    · rw [slots, List.length_cons] at hs
      have := hv.lower hd
      exact Or.inr ⟨hn, by omega, v, ⟨hv, by omega⟩, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨hn, he, v, hv, rfl⟩)
    · exact ⟨hv.1.extend hd, (wrap_size hd v e).mpr hv.2⟩
    · exact ⟨hv.1.extra hn, by rw [slots, List.length_cons, hv.2]; omega⟩

theorem replicate_b (e : Nat) :
    turns (List.replicate e b) = 0 ∧ slots (List.replicate e b) = List.replicate e 0 := by
  induction e with
  | zero => exact ⟨rfl, rfl⟩
  | succ e ih => simp only [List.replicate_succ, turns, slots, ih, and_self]

theorem class_zero {d e : Nat} (hd : 2 ≤ d) (w : Word) :
    Class d 0 e w ↔ w = List.replicate (e+1) b := by
  obtain ⟨ha, hs⟩ := replicate_b (e+1)
  constructor
  · rintro ⟨h, he⟩
    rw [base_zero hd] at he
    apply word_ext (h.1.trans ha.symm)
    rw [hs, show e+1 = (slots w).length by omega]
    apply List.eq_replicate_of_mem
    intro t ht
    have := slots_bounded w _ ht
    have := h.1
    omega
  · intro h
    subst w
    unfold Class Fits
    rw [hs, base_zero hd, List.length_replicate]
    refine ⟨⟨ha, ?_, ?_⟩, by omega⟩
    · intro t ht
      rw [(List.mem_replicate.mp ht).2, Nat.zero_mod]
      omega
    · intro t _ ht
      exact List.mem_replicate.mpr ⟨by omega, by omega⟩

def build (d : Nat) : Nat → Nat → List Word
  | 0, e => [List.replicate (e+1) b]
  | A+1, 0 => (build d A 0).map (wrap d (A+1))
  | A+1, e+1 =>
    (build d A (e+1)).map (wrap d (A+1)) ++
      if (A+1) % (d+1) = 1 then [] else (build d (A+1) e).map (b :: ·)

theorem build_spec {d : Nat} (hd : 2 ≤ d) (A e : Nat) (w : Word) :
    w ∈ build d A e ↔ Class d A e w := by
  induction A generalizing e w with
  | zero => rw [build, List.mem_singleton, class_zero hd]
  | succ A ih =>
    induction e generalizing w with
    | zero =>
      rw [build, List.mem_map, class_succ hd]
      simp only [ih, Nat.lt_irrefl, false_and, and_false, or_false]
    | succ e ie =>
      rw [build, List.mem_append, List.mem_map, class_succ hd]
      split
      · rename_i h
        simp only [ih, List.not_mem_nil, or_false, h, ne_eq, not_true_eq_false, false_and]
      · rename_i h
        simp only [ih, List.mem_map, ie, h, Nat.succ_pos, Nat.succ_sub_one, ne_eq,
          not_false_eq_true, true_and]

theorem build_distinct {d : Nat} (hd : 2 ≤ d) (A e : Nat) : (build d A e).Nodup := by
  induction A generalizing e with
  | zero => simp [build]
  | succ A ih =>
    have hw (e : Nat) : ((build d A e).map (wrap d (A+1))).Nodup := by
      apply nodup_map_of_inj (ih e)
      intro x y h
      unfold wrap at h
      split at h <;> simp only [List.cons.injEq, true_and] at h <;> exact h
    induction e with
    | zero => rw [build]; exact hw _
    | succ e ie =>
      rw [build]
      split
      · rw [List.append_nil]; exact hw _
      · rw [List.nodup_append]
        refine ⟨hw _, nodup_map_of_inj ie (fun _ _ h => (List.cons.inj h).2), ?_⟩
        intro v hv w hw'
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw'
        exact wrap_disjoint ((build_spec hd _ _ _).mp hy).1 x

end Circular
