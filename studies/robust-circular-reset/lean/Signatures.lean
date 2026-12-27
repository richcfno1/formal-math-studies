import Minimum

namespace Circular
open Cmd

/-!
  A signature records the additive inverse of each slot residue. At
  budget 2*d, its labels recover the steps of a primitive Dyck path.
  Ballot x y uses x+1 up steps and y down steps, including the first up.
-/

def label (d t : Nat) := (d+1 - t % (d+1)) % (d+1)

def signature (d : Nat) (w : Word) := (slots w).map (label d)

theorem label_iff {d i t : Nat} (hi : i ≤ d) :
    label d t = i ↔ (t+i) % (d+1) = 0 := by
  have hm : t % (d+1) < d+1 := Nat.mod_lt _ (by omega)
  rw [label, ← Nat.mod_add_mod]
  by_cases ht : t % (d+1) = 0
  · rw [ht, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : d+1-t%(d+1) < d+1)]
    by_cases h : t%(d+1) + i < d+1
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [Nat.mod_eq_sub_mod (by omega : t%(d+1)+i ≥ d+1),
          Nat.mod_eq_of_lt (by omega : t%(d+1)+i-(d+1) < d+1)]; omega

inductive Ballot : List Nat → Nat → Nat → Prop
  | start : Ballot [0] 0 0
  | up {s x y} : Ballot s x y → y ≤ x → Ballot ((x+1)::s) (x+1) y
  | down {s x y} : Ballot s x y → y ≤ x → Ballot (y::s) x (y+1)

theorem Ballot.bounds {s : List Nat} {x y : Nat} (h : Ballot s x y) :
    s.length = x+1+y ∧ y ≤ x+1 := by
  induction h with
  | start => simp
  | up _ _ ih => rw [List.length_cons]; omega
  | down _ _ ih => rw [List.length_cons]; omega

theorem Lead.tail {d t : Nat} {s : List Nat} (h : Lead d (t::s)) : Lead d s :=
  fun l r v he => h (t::l) r v (congrArg (t::·) he)

theorem Lead.cons {d t : Nat} {s : List Nat} (h : Lead d s)
    (hle : shadow d s < hits d 0 s) : Lead d (t::s) := by
  intro l r v he hv
  cases l with
  | nil => rw [← (List.cons.inj he).2]; exact hle
  | cons u l => exact h l r v (List.cons.inj he).2 hv

theorem Trace.ballot {d i j : Nat} {s : List Nat} (h : Trace d s i j)
    (hl : Lead d s) (hi : 0 < i) : 0 ∈ s ∧ Ballot (s.map (label d)) (i-1) j := by
  induction h with
  | empty => omega
  | @up s i j t h hid hg ih =>
    have hb := h.bounds
    have hr := h.values
    rw [List.map_cons, (label_iff (by omega : i ≤ d)).mpr hg]
    by_cases he : i = 0
    · have ht : t = 0 := by
        by_cases ht : t = 0
        · exact ht
        · have := hl [] s t rfl (by omega)
          omega
      have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst s t i
      rw [show j = 0 by omega]
      exact ⟨List.mem_cons_self, Ballot.start⟩
    · have ht : 0 < t := by
        by_cases ht : t = 0
        · rw [ht, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hg
          omega
        · omega
      have := hl [] s t rfl ht
      obtain ⟨hz, hp⟩ := ih hl.tail (by omega)
      have hu := hp.up (by omega)
      rw [Nat.sub_add_cancel (by omega)] at hu
      exact ⟨List.mem_cons_of_mem _ hz, hu⟩
  | @down s i j t h hj hg ih =>
    have hb := h.bounds
    obtain ⟨hz, hp⟩ := ih hl.tail (by omega)
    rw [List.map_cons, (label_iff (by omega : j ≤ d)).mpr hg]
    exact ⟨List.mem_cons_of_mem _ hz, hp.down (by omega)⟩

theorem zero_tail {s : List Nat} {t : Nat} (ho : Ordered (t::s)) (h : 0 ∈ t::s)
    (hp : 0 < s.length) : 0 ∈ s := by
  rcases List.mem_cons.mp h with he | he
  · cases s with
    | nil => simp at hp
    | cons v s =>
      have := (ordered_cons.mp ho).1 v List.mem_cons_self
      rw [show v = 0 by omega]; exact List.mem_cons_self
  · exact he

theorem ballot_trace {s : List Nat} {d x y : Nat} (hx : x < d)
    (ho : Ordered s) (hz : 0 ∈ s) (h : Ballot (s.map (label d)) x y) :
    Trace d s (x+1) y ∧ Lead d s := by
  induction s generalizing x y with
  | nil => cases hz
  | cons t s ih =>
    generalize he : (t::s).map (label d) = v at h
    rw [List.map_cons] at he
    cases h with
    | start =>
      have hs : s = [] := by simpa using (List.cons.inj he).2
      subst s
      have ht := List.mem_singleton.mp hz
      subst t
      refine ⟨Trace.empty.up hx (by simp), ?_⟩
      intro l r v he hv
      have : v ∈ [0] := by rw [he]; exact List.mem_append.mpr (.inr List.mem_cons_self)
      have := List.mem_singleton.mp this
      omega
    | @up _ i j hp hj =>
      rw [← (List.cons.inj he).2] at hp
      have hb := hp.bounds
      rw [List.length_map] at hb
      obtain ⟨htr,hl⟩ := ih (by omega : i < d) (ordered_cons.mp ho).2
        (zero_tail ho hz (by omega)) hp
      exact ⟨htr.up hx ((label_iff (by omega : i+1 ≤ d)).mp (List.cons.inj he).1),
        hl.cons (by have := htr.values; omega)⟩
    | @down _ i j hp hj =>
      rw [← (List.cons.inj he).2] at hp
      have hb := hp.bounds
      rw [List.length_map] at hb
      obtain ⟨htr,hl⟩ := ih hx (ordered_cons.mp ho).2 (zero_tail ho hz (by omega)) hp
      exact ⟨htr.down (by omega) ((label_iff (by omega : j ≤ d)).mp (List.cons.inj he).1),
        hl.cons (by have := htr.values; omega)⟩

theorem signature_iff {d : Nat} (hd : 2 ≤ d) (w : Word) :
    Robust d w ∧ (slots w).length = 2*d ↔
    0 ∈ slots w ∧ Ballot (signature d w) (d-1) d := by
  rw [minimal_slots_iff hd]
  constructor
  · exact fun ⟨h,hl⟩ => h.ballot hl (by omega)
  · rintro ⟨hz,hb⟩
    have h := ballot_trace (by omega : d-1 < d) (slots_ordered w) hz hb
    rwa [Nat.sub_add_cancel (by omega)] at h

theorem realize_label {d i : Nat} (hi : i ≤ d) (w : Word) :
    ∃ v, signature d v = i :: signature d w ∧ (0 ∈ slots w → 0 ∈ slots v) := by
  let t := (turns w + 1)*(d+1) - i
  have hm := Nat.mul_le_mul_left (turns w) (show 1 ≤ d+1 by omega)
  rw [Nat.mul_one] at hm
  have hle : turns w ≤ t := by unfold t; rw [Nat.succ_mul]; omega
  have he : t + i = (turns w + 1)*(d+1) := by unfold t; rw [Nat.succ_mul]; omega
  have ht : label d t = i := (label_iff hi).mpr (by rw [he, Nat.mul_mod_left])
  refine ⟨b :: (List.replicate (t-turns w) a ++ w), ?_⟩
  rw [signature, signature, slots, (block _ _).1, (block _ _).2, Nat.sub_add_cancel hle,
    List.map_cons, ht]
  exact ⟨rfl, fun h => List.mem_cons_of_mem _ h⟩

theorem Ballot.realize {s : List Nat} {d x y : Nat} (h : Ballot s x y)
    (hx : x < d) : ∃ w, 0 ∈ slots w ∧ signature d w = s := by
  induction h with
  | start =>
    refine ⟨[b], List.mem_cons_self, ?_⟩
    change [label d 0] = [0]
    simp [label]
  | up _ _ ih =>
    obtain ⟨w,hz,he⟩ := ih (by omega)
    obtain ⟨v,hv,hz'⟩ := realize_label (Nat.le_of_lt hx) w
    exact ⟨v,hz' hz, by rw [hv, he]⟩
  | @down s x y _ _ ih =>
    obtain ⟨w,hz,he⟩ := ih hx
    obtain ⟨v,hv,hz'⟩ := realize_label (by omega : y ≤ d) w
    exact ⟨v,hz' hz, by rw [hv, he]⟩

/-! Exact Catalan enumeration of all signatures at minimum collapse cost. -/

/-- After the initial up step, extend only while the path stays
    strictly positive. The final down step is supplied separately. -/
def paths : Nat → Nat → List (List Nat)
  | 0, 0 => [[0]]
  | 0, _+1 => []
  | x+1, 0 => (paths x 0).map ((x+1) :: ·)
  | x+1, y+1 =>
    if y ≤ x then
      (paths x (y+1)).map ((x+1)::·) ++ (paths (x+1) y).map (y::·)
    else []

theorem paths_spec (x y : Nat) (s : List Nat) :
    s ∈ paths x y ↔ y ≤ x ∧ Ballot s x y := by
  induction x generalizing y s with
  | zero =>
    cases y with
    | zero =>
      rw [paths, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨Nat.le_refl _, Ballot.start⟩
      · rintro ⟨_,h⟩; cases h; rfl
    | succ y =>
      rw [paths]
      exact ⟨fun h => False.elim (List.not_mem_nil h), fun ⟨h,_⟩ => by omega⟩
  | succ x ih =>
    induction y generalizing s with
    | zero =>
      rw [paths, List.mem_map]
      constructor
      · rintro ⟨v,h,rfl⟩
        have hv := (ih _ _).mp h
        exact ⟨by omega, hv.2.up hv.1⟩
      · rintro ⟨_,h⟩
        cases h with
        | up h hy => exact ⟨_, (ih _ _).mpr ⟨hy,h⟩,rfl⟩
    | succ y iy =>
      rw [paths]
      split
      · rename_i hy
        rw [List.mem_append, List.mem_map, List.mem_map]
        constructor
        · rintro (⟨v,h,rfl⟩ | ⟨v,h,rfl⟩)
          · have hv := (ih _ _).mp h
            exact ⟨by omega, hv.2.up hv.1⟩
          · have hv := (iy _).mp h
            exact ⟨by omega, hv.2.down hv.1⟩
        · rintro ⟨_,h⟩
          cases h with
          | up h h' => exact Or.inl ⟨_,(ih _ _).mpr ⟨h',h⟩,rfl⟩
          | down h h' => exact Or.inr ⟨_,(iy _).mpr ⟨h',h⟩,rfl⟩
      · exact ⟨fun h => False.elim (List.not_mem_nil h), fun ⟨h,_⟩ => by omega⟩

theorem paths_distinct (x y : Nat) : (paths x y).Nodup := by
  have hc (i : Nat) {l : List (List Nat)} (h : l.Nodup) :
      (l.map (i :: ·)).Nodup := nodup_map_of_inj h (fun _ _ h => (List.cons.inj h).2)
  induction x generalizing y with
  | zero => cases y <;> simp [paths]
  | succ x ih =>
    induction y with
    | zero => rw [paths]; exact hc _ (ih _)
    | succ y iy =>
      rw [paths]
      split
      · rw [List.nodup_append]
        refine ⟨hc _ (ih _), hc _ iy, ?_⟩
        intro s hs t ht
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hs
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht
        intro he
        have := (List.cons.inj he).1
        omega
      · exact List.Pairwise.nil

theorem pascal (n k : Nat) : binom (n+1) (k+1) = binom n (k+1) + binom n k := by rw [binom]

theorem binom_swap (x y : Nat) : binom (x+y) x = binom (x+y) y := by
  induction x generalizing y with
  | zero => rw [Nat.zero_add, binom_self, binom]
  | succ x ih =>
    induction y with
    | zero => rw [Nat.add_zero, binom_self, binom]
    | succ y iy =>
      rw [Nat.add_succ (x+1) y, pascal _ x, pascal _ y, iy,
        show x+1+y = x+(y+1) by omega, ih]
      omega

theorem paths_length {x y : Nat} (hy : y ≤ x+1) :
    (paths x y).length + binom (x+y) (x+1) = binom (x+y) x := by
  induction x generalizing y with
  | zero =>
    rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;> simp [paths, binom]
  | succ x ih =>
    induction y with
    | zero =>
      have hi := ih (show 0 ≤ x+1 by omega)
      rw [Nat.add_zero, binom_above (by omega), binom_self] at hi
      rw [paths, List.length_map, Nat.add_zero, binom_above (by omega), binom_self]
      omega
    | succ y iy =>
      rw [paths]
      split
      · rename_i h
        have h1 := ih (show y+1 ≤ x+1 by omega)
        have h2 := iy (by omega)
        rw [List.length_append, List.length_map, List.length_map,
          Nat.add_succ (x+1) y, pascal _ (x+1), pascal _ x]
        rw [show x+(y+1) = x+1+y by omega] at h1
        omega
      · have h : y+1 = x+1+1 := by omega
        rw [List.length_nil, Nat.zero_add, h, binom_swap]

def signatures (d : Nat) := (paths (d-1) (d-1)).map ((d-1)::·)

theorem signatures_spec {d : Nat} (hd : 2 ≤ d) (s : List Nat) :
    s ∈ signatures d ↔ Ballot s (d-1) d := by
  rw [signatures, List.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    have h := (paths_spec _ _ _).mp hv
    have hh := h.2.down h.1
    rwa [Nat.sub_add_cancel (by omega)] at hh
  · intro h
    generalize he : d-1 = x at h
    generalize hy : d = y at h
    cases h with
    | start => omega
    | up _ _ => omega
    | @down t i j hp _ =>
      have hj : j = d-1 := by omega
      rw [← he, hj] at hp
      rw [hj, ← he]
      exact ⟨_, (paths_spec _ _ _).mpr ⟨Nat.le_refl _, hp⟩, rfl⟩

/-- Signatures identify residue lists, ignoring the numbers of full
    turns between commands. There are Catalan(d-1) distinct lists. -/
theorem signature_count {d : Nat} (hd : 2 ≤ d) :
    (∀ s, s ∈ signatures d ↔
      ∃ w, Robust d w ∧ (slots w).length = 2*d ∧ signature d w = s) ∧
    (signatures d).Nodup ∧
    (signatures d).length + binom (2*(d-1)) d = binom (2*(d-1)) (d-1) := by
  refine ⟨?_, nodup_map_of_inj (paths_distinct _ _) (fun _ _ h => (List.cons.inj h).2), ?_⟩
  · intro s
    rw [signatures_spec hd]
    constructor
    · intro h
      obtain ⟨w,hz,he⟩ := h.realize (by omega : d-1 < d)
      obtain ⟨hr,hb⟩ := (signature_iff hd w).mpr ⟨hz,by rw [he]; exact h⟩
      exact ⟨w,hr,hb,he⟩
    · rintro ⟨w,hr,hb,rfl⟩
      exact ((signature_iff hd w).mp ⟨hr,hb⟩).2
  · have h := paths_length (show d-1 ≤ d-1+1 by omega)
    rw [Nat.sub_add_cancel (by omega)] at h
    rw [signatures, List.length_map, show 2*(d-1) = d-1+(d-1) by omega]
    exact h

end Circular
