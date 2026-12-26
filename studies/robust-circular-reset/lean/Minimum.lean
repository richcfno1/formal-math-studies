import Enumerator

namespace Circular
open Cmd

/-!
  Pascal coefficients and exact enumeration at every length in the
  short window. All counts refer to lists without repeated words.
-/

/-- Binomial coefficients via Pascal's recursion. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n (k+1) + binom n k

theorem binom_above {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [binom, ih (by omega), ih (by omega)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [binom, binom_above (by omega), ih]

theorem binom_one (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [binom, binom, ih]

theorem build_length {d A : Nat} (hd : 2 ≤ d) (ha : A ≤ d*d+d) (e : Nat) :
    (build d A e).length = binom (room d A + e) e := by
  induction A generalizing e with
  | zero =>
    rw [build, List.length_singleton, room, Nat.zero_sub, Nat.zero_add, binom_self]
  | succ A ih =>
    induction e with
    | zero =>
      rw [build, List.length_map, ih (by omega), binom, binom]
    | succ e ie =>
      rw [build, List.length_append, List.length_map, ih (by omega)]
      split
      · rename_i h
        rw [List.length_nil, Nat.add_zero, room_succ hd ha, ite_eq_left h, Nat.add_zero (room d A)]
      · rename_i h
        rw [List.length_map, ie, room_succ hd ha, ite_eq_right h,
          Nat.add_succ (room d A+1), binom, show room d A+1+e = room d A+(e+1) by omega]

theorem build_zero_length (d A : Nat) : (build d A 0).length = 1 := by
  induction A with
  | zero => rw [build, List.length_singleton]
  | succ A ih => rw [build, List.length_map, ih]

theorem class_full {d A e : Nat} {w : Word} (hd : 2 ≤ d)
    (hl : d*d+1 ≤ A) (hu : A+e ≤ d*d+d+1) :
    Class d A e w ↔ Robust d w ∧ turns w = A ∧ (slots w).length = 2*d+e := by
  rw [Class, base_full hl]
  constructor
  · rintro ⟨⟨ha, hn, hc⟩, he⟩
    exact ⟨robust_of_pattern hd ⟨core_iff_subset.mpr (fun {t} ht =>
      hc t ht (Nat.le_trans (rungs_bounded d t ht) hl)), hn⟩, ha, he⟩
  · rintro ⟨h, ha, he⟩
    have hw : w.length ≤ (d+1)*(d+1)+d := by
      rw [length_eq, Nat.succ_mul, Nat.mul_succ]; omega
    obtain ⟨hc, hn⟩ := (short_window hd hw).mp h
    exact ⟨⟨ha, hn, fun _ ht _ => core_iff_subset.mp hc ht⟩, he⟩

/-- A slice with e extra b's and k-e extra rotations. -/
def slice (d k e : Nat) := build d (d*d+1 + (k-e)) e

theorem slice_spec {d k e : Nat} (hd : 2 ≤ d) (hk : k ≤ d) (he : e ≤ k) (w : Word) :
    w ∈ slice d k e ↔
      Robust d w ∧ w.length = (d+1)*(d+1)+k ∧ (slots w).length = 2*d+e := by
  rw [slice, build_spec hd, class_full hd (by omega) (by omega), length_eq,
    Nat.succ_mul d (d+1), Nat.mul_succ d d]
  constructor <;> rintro ⟨h, h1, h2⟩ <;> exact ⟨h, by omega, h2⟩

theorem slice_length {d k e : Nat} (hd : 2 ≤ d) (hk : k ≤ d) (he : e ≤ k) :
    (slice d k e).length = binom (d*d+1-d+k) e := by
  have hdd := Nat.mul_le_mul_right d (show 1 ≤ d by omega)
  rw [Nat.one_mul] at hdd
  by_cases hz : e = 0
  · subst e; rw [slice, build_zero_length, binom]
  rw [slice, build_length hd (by omega), room_full (by omega)]
  congr 1
  omega

def through (d k : Nat) : Nat → List Word
  | 0 => slice d k 0
  | e+1 => through d k e ++ slice d k (e+1)

def partialRow (n : Nat) : Nat → Nat
  | 0 => binom n 0
  | e+1 => partialRow n e + binom n (e+1)

theorem through_spec {d k e : Nat} (hd : 2 ≤ d) (hk : k ≤ d) (he : e ≤ k) (w : Word) :
    w ∈ through d k e ↔
      Robust d w ∧ w.length = (d+1)*(d+1)+k ∧ (slots w).length ≤ 2*d+e := by
  induction e with
  | zero =>
    rw [through, slice_spec hd hk he]
    constructor
    · rintro ⟨h, hl, hb⟩; exact ⟨h, hl, by omega⟩
    · rintro ⟨h, hl, hb⟩
      have := h.slots_lower hd
      exact ⟨h, hl, by omega⟩
  | succ e ih =>
    rw [through, List.mem_append, slice_spec hd hk he, ih (by omega)]
    constructor
    · rintro (⟨h,h1,h2⟩ | ⟨h,h1,h2⟩) <;> exact ⟨h,h1,by omega⟩
    · rintro ⟨h,h1,h2⟩
      by_cases h' : (slots w).length ≤ 2*d+e
      · exact Or.inl ⟨h,h1,h'⟩
      · exact Or.inr ⟨h,h1,by omega⟩

theorem through_distinct {d k e : Nat} (hd : 2 ≤ d) (hk : k ≤ d) (he : e ≤ k) :
    (through d k e).Nodup := by
  induction e with
  | zero => rw [through, slice]; exact build_distinct hd _ _
  | succ e ih =>
    rw [through, List.nodup_append]
    refine ⟨ih (by omega), build_distinct hd _ _, ?_⟩
    intro v hv w hw heq
    subst w
    have := (through_spec hd hk (by omega : e ≤ k) v).mp hv
    have := (slice_spec hd hk he v).mp hw
    omega

theorem through_length {d k e : Nat} (hd : 2 ≤ d) (hk : k ≤ d) (he : e ≤ k) :
    (through d k e).length = partialRow (d*d+1-d+k) e := by
  induction e with
  | zero => rw [through, slice_length hd hk he, partialRow]
  | succ e ih =>
    rw [through, List.length_append, slice_length hd hk he, ih (by omega), partialRow]

def solutions (d k : Nat) := through d k k

theorem exact_count {d k : Nat} (hd : 2 ≤ d) (hk : k ≤ d) :
    (∀ w, w ∈ solutions d k ↔ Robust d w ∧ w.length = (d+1)*(d+1)+k) ∧
    (solutions d k).Nodup ∧ (solutions d k).length = partialRow (d*d+1-d+k) k := by
  refine ⟨?_, through_distinct hd hk (Nat.le_refl _), through_length hd hk (Nat.le_refl _)⟩
  intro w
  rw [solutions, through_spec hd hk (Nat.le_refl _)]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨h, hl⟩
    have := h.turns_lower hd
    refine ⟨h, hl, ?_⟩
    rw [length_eq, Nat.succ_mul, Nat.mul_succ] at hl
    omega

theorem next_count {d : Nat} (hd : 2 ≤ d) :
    (solutions d 1).length = (d+1)*(d+1)+5-3*(d+1) := by
  have hdd := Nat.mul_le_mul_right d (show 1 ≤ d by omega)
  rw [Nat.one_mul] at hdd
  rw [(exact_count hd (by omega : 1 ≤ d)).2.2, partialRow, partialRow, binom, binom_one,
    Nat.succ_mul, Nat.mul_succ]
  omega

/-!
  Explicit construction and unique shortest word. Here d = n-1 ≥ 2.
-/

def middle (d : Nat) : Nat → Word
  | 0 => a :: b :: (List.replicate d a ++ [b])
  | k+1 => a :: b :: (List.replicate (d-1) a ++ b :: middle d k)

/-- The word P C^(d-2) T, written in chronological order. -/
def optimum (d : Nat) : Word :=
  b :: (List.replicate d a ++ b :: middle d (d-2))

theorem block (m : Nat) (w : Word) :
    turns (List.replicate m a ++ w) = m + turns w ∧
    slots (List.replicate m a ++ w) = slots w := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, turns, slots, ih, and_true]
    omega

theorem middle_profile {d : Nat} (hd : 2 ≤ d) (k : Nat) :
    turns (middle d k) = (k+1)*d+1 ∧ (slots (middle d k)).length = 2*k+2 ∧
    (∀ i, i ≤ k+1 → i*d ∈ slots (middle d k)) ∧
    (∀ i, 1 ≤ i → i ≤ k → i*d+1 ∈ slots (middle d k)) := by
  induction k with
  | zero =>
    simp only [middle, turns, slots, block, Nat.zero_add, Nat.one_mul, Nat.add_zero, List.length_cons, List.length_nil]
    refine ⟨True.intro, True.intro, ?_, fun i hi hi' => by omega⟩
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp
  | succ k ih =>
    obtain ⟨ha, hb, hu, hv⟩ := ih
    simp only [middle, turns, slots, block, List.length_cons, ha, hb]
    have he : d-1+((k+1)*d+1) = (k+1+1)*d := by rw [Nat.succ_mul (k+1) d]; omega
    rw [he]
    refine ⟨rfl, by omega, ?_, ?_⟩
    · intro i hi
      by_cases h : i = k+1+1
      · subst i; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hu _ (by omega)))
    · intro i hi hi'
      by_cases h : i = k+1
      · subst i; exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hv _ hi (by omega)))

theorem optimum_profile {d : Nat} (hd : 2 ≤ d) :
    turns (optimum d) = d*d+1 ∧ (slots (optimum d)).length = 2*d ∧
    Core d (slots (optimum d)) := by
  obtain ⟨ha, hb, hu, hv⟩ := middle_profile hd (d-2)
  have he : d+((d-2+1)*d+1) = d*d+1 := by
    have hh : (d-2+1)*d + d = d*d := by
      rw [← Nat.succ_mul, show (d-2+1).succ = d by omega]
    omega
  simp only [optimum, turns, slots, block, List.length_cons, ha, hb, he]
  refine ⟨True.intro, by omega, fun i hi =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hu _ (by omega))), ?_⟩
  intro i hi hi'
  by_cases h : i = d
  · subst i; exact List.mem_cons_self
  by_cases h' : i = d-2+1
  · subst i; exact List.mem_cons_of_mem _ List.mem_cons_self
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hv i hi (by omega)))

theorem optimum_robust {d : Nat} (hd : 2 ≤ d) : Robust d (optimum d) := by
  obtain ⟨_, hb, hc⟩ := optimum_profile hd
  apply robust_of_pattern hd
  refine ⟨hc, ?_⟩
  intro t ht
  apply rungs_clean hd
  apply Classical.byContradiction
  intro hn
  have hnd := List.nodup_cons.mpr ⟨hn, rungs_distinct hd⟩
  have hs : t :: rungs d ⊆ slots (optimum d) := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ht
    · exact core_iff_subset.mp hc hu
  have := hnd.length_le_of_subset hs
  rw [List.length_cons, rungs_length, hb] at this
  omega

theorem optimum_length {d : Nat} (hd : 2 ≤ d) : (optimum d).length = (d+1)*(d+1) := by
  obtain ⟨ha, hb, _⟩ := optimum_profile hd
  rw [length_eq, ha, hb, Nat.succ_mul d (d+1), Nat.mul_succ d d]
  omega

theorem unique_minimum {d : Nat} (hd : 2 ≤ d) (w : Word) :
    Robust d w ∧ w.length ≤ (d+1)*(d+1) ↔ w = optimum d := by
  constructor
  · rintro ⟨h, hw⟩
    have := h.length_lower hd
    obtain ⟨hs, _, hl⟩ := exact_count hd (by omega : 0 ≤ d)
    have he : (solutions d 0).length = 1 := by rw [hl, partialRow, binom]
    obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp he
    have h1 := (hs w).mpr ⟨h, by omega⟩
    have h2 := (hs (optimum d)).mpr ⟨optimum_robust hd, optimum_length hd⟩
    rw [hv, List.mem_singleton] at h1 h2
    exact h1.trans h2.symm
  · rintro rfl
    exact ⟨optimum_robust hd, Nat.le_of_eq (optimum_length hd)⟩

theorem unique_minimum_states {n : Nat} (hn : 3 ≤ n) (w : Word) :
    Robust (n-1) w ∧ w.length ≤ n*n ↔ w = optimum (n-1) := by
  have h := unique_minimum (by omega : 2 ≤ n-1) w
  rwa [Nat.sub_add_cancel (by omega)] at h

theorem sample_three : optimum 2 = [b,a,a,b,a,b,a,a,b] := by decide

theorem sample_four : optimum 3 = [b,a,a,a,b,a,b,a,a,b,a,b,a,a,a,b] := by decide

end Circular
