import Machine

namespace Circular
open Cmd

/-!
  A counter attains a prescribed height by following an increasing ladder
  of trigger times. In the opposite direction its ith trigger cannot beat
  time i*d, and one missed rung costs at least a whole revolution.
-/

theorem tick_ge (d p t j : Nat) : j ≤ tick d p t j := by
  unfold tick; split <;> omega

theorem trigger_step {d p t i j : Nat} (h : (t+i) % (d+1) = p) (hle : i ≤ j) :
    i + 1 ≤ tick d p t j := by
  by_cases e : j = i
  · subst j; rw [tick, ite_eq_left h]; omega
  · have := tick_ge d p t j; omega

theorem ladder {d p k : Nat} {s : List Nat} {f : Nat → Nat} (hs : Ordered s)
    (hm : ∀ i j, i < j → j < k → f i < f j)
    (hf : ∀ i, i < k → f i ∈ s ∧ (f i + i) % (d+1) = p) :
    k ≤ hits d p s := by
  induction s generalizing k with
  | nil =>
    cases k with
    | zero => omega
    | succ i => exact False.elim (List.not_mem_nil (hf i (by omega)).1)
  | cons t s ih =>
    obtain ⟨hb, ho⟩ := ordered_cons.mp hs
    rw [hits]
    cases k with
    | zero => omega
    | succ i =>
      obtain ⟨hmem, hg⟩ := hf i (by omega)
      have hi := List.mem_cons.mp hmem
      by_cases h : f i = t
      · rw [h] at hg
        apply trigger_step hg
        apply ih ho (fun j l hj hl => hm j l hj (by omega))
        intro j hj
        have := hm j i hj (by omega)
        exact ⟨(List.mem_cons.mp (hf j (by omega)).1).resolve_left (by omega), (hf j (by omega)).2⟩
      · apply Nat.le_trans _ (tick_ge d p t _)
        apply ih ho hm
        intro j hj
        have ht := hb _ (hi.resolve_left h)
        obtain ⟨hj', hg'⟩ := hf j hj
        refine ⟨(List.mem_cons.mp hj').resolve_left ?_, hg'⟩
        by_cases e : j = i
        · exact e ▸ h
        · have := hm j i (by omega) (by omega); omega

theorem first_hit {s : List Nat} {t d p : Nat} (ht : t ∈ s) (hp : t % (d+1) = p) :
    1 ≤ hits d p s := by
  induction s with
  | nil => cases ht
  | cons v s ih =>
    rw [hits]
    rcases List.mem_cons.mp ht with rfl | ht
    · exact trigger_step hp (Nat.zero_le _)
    · exact Nat.le_trans (ih ht) (tick_ge _ _ _ _)

theorem no_hit {s : List Nat} {d p : Nat} (hp : ∀ t, t ∈ s → t % (d+1) ≠ p) :
    hits d p s = 0 := by
  induction s with
  | nil => rfl
  | cons v s ih =>
    rw [hits, ih (fun t ht => hp t (List.mem_cons_of_mem v ht)),
      tick, Nat.add_zero, ite_eq_right (hp v List.mem_cons_self)]

theorem trigger_mod (d i : Nat) : (i*d+i) % (d+1) = 0 := by
  rw [← Nat.mul_succ, Nat.mul_mod_left]

theorem trigger_time {d i t : Nat} (hg : (t+i) % (d+1) = 0)
    (hprev : ∀ j, i = j+1 → j*d ≤ t) :
    i*d ≤ t ∧ (t < i*d + (d+1) → t = i*d) := by
  obtain ⟨k, hk⟩ := ((Nat.mod_eq_iff.mp hg).resolve_left (by omega)).2
  have hki : i ≤ k := by
    cases i with
    | zero => omega
    | succ j =>
      have := hprev j rfl
      by_cases h : k ≤ j
      · have h' := Nat.mul_le_mul_left (d+1) h
        rw [Nat.mul_comm (d+1) j, Nat.mul_succ] at h'
        omega
      · omega
  have hle := Nat.mul_le_mul_left (d+1) hki
  rw [Nat.mul_comm (d+1) i, Nat.mul_succ] at hle
  refine ⟨by omega, ?_⟩
  intro ht
  by_cases he : k = i
  · rw [he, Nat.mul_comm (d+1) i, Nat.mul_succ] at hk; omega
  · have h' := Nat.mul_le_mul_left (d+1) (show i+1 ≤ k by omega)
    rw [Nat.mul_succ, Nat.mul_comm (d+1) i, Nat.mul_succ] at h'
    omega

theorem speed {s : List Nat} {d i : Nat} (hs : Ordered s) (h : i+1 ≤ hits d 0 s) :
    ∃ t ∈ s, (t+i) % (d+1) = 0 ∧ i*d ≤ t ∧
      (t < i*d + (d+1) → ∀ j, j ≤ i → j*d ∈ s) := by
  induction s generalizing i with
  | nil => rw [hits] at h; omega
  | cons t s ih =>
    obtain ⟨hb, ho⟩ := ordered_cons.mp hs
    by_cases hi : i+1 ≤ hits d 0 s
    · obtain ⟨v, hv, hg, hl, hall⟩ := ih ho hi
      exact ⟨v, List.mem_cons_of_mem _ hv, hg, hl, fun ht j hj =>
        List.mem_cons_of_mem _ (hall ht j hj)⟩
    rw [hits, tick] at h
    split at h
    · rename_i hg
      have he : hits d 0 s = i := by omega
      rw [he] at hg
      have hp : ∀ j, i = j+1 → j*d ≤ t := by
        intro j hj
        obtain ⟨v, hv, _, hl, _⟩ := ih ho (show j+1 ≤ hits d 0 s by omega)
        exact Nat.le_trans hl (hb v hv)
      obtain ⟨hl, heq⟩ := trigger_time hg hp
      refine ⟨t, List.mem_cons_self, hg, hl, ?_⟩
      intro ht j hj
      have ht' := heq ht
      by_cases hji : j = i
      · rw [hji, ← ht']; exact List.mem_cons_self
      cases i with
      | zero => omega
      | succ i =>
        obtain ⟨v, hv, _, _, hall⟩ := ih ho (show i+1 ≤ hits d 0 s by omega)
        have := hb v hv
        rw [Nat.succ_mul] at ht'
        exact List.mem_cons_of_mem _ (hall (by omega) j (by omega))
    · omega

theorem speed_bound {s : List Nat} {d i A : Nat} (hs : Ordered s) (hb : Bounded s A)
    (h : i+1 ≤ hits d 0 s) : i*d ≤ A := by
  obtain ⟨t, ht, _, hl, _⟩ := speed hs h
  exact Nat.le_trans hl (hb _ ht)

theorem cut_ordered {s : List Nat} (hs : Ordered s) (k : Nat) : Ordered (s.map (cut k)) := by
  rw [Ordered, List.pairwise_map]
  apply List.Pairwise.imp _ hs
  intro i j h
  unfold cut; split <;> split <;> omega

theorem cut_bounded {s : List Nat} {A k : Nat} (hb : Bounded s A) (hk : k ≤ A) :
    Bounded (s.map (cut k)) (A-1) := by
  intro v hv
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
  have := hb t ht
  unfold cut; split <;> omega

/-- Least upper-counter value over zero or one omitted b. -/
def shadow (d : Nat) : List Nat → Nat
  | [] => 0
  | t :: s => min (hits d 0 s) (tick d 0 t (shadow d s))

theorem shadow_attained (s : List Nat) (d : Nat) :
    shadow d s = hits d 0 s ∨
    ∃ l r t, s = l ++ t :: r ∧ shadow d s = hits d 0 (l ++ r) := by
  induction s with
  | nil => exact Or.inl rfl
  | cons t s ih =>
    rw [shadow]
    by_cases h : hits d 0 s ≤ tick d 0 t (shadow d s)
    · exact Or.inr ⟨[], s, t, rfl, by rw [Nat.min_eq_left h]; rfl⟩
    rw [Nat.min_eq_right (by omega)]
    rcases ih with he | ⟨l, r, v, hs, he⟩
    · left; rw [he, hits]
    · exact Or.inr ⟨t :: l, r, v, congrArg (t :: ·) hs, by rw [he]; rfl⟩

theorem disjoint_triggers {d t i j : Nat} (hj : j ≤ i) (hi : i < d)
    (h1 : (t+i) % (d+1) = 0) (h2 : (t+j) % (d+1) = 0) : i = j := by
  have h : (t+j+(i-j)) % (d+1) = 0 := by rw [show t+j+(i-j) = t+i by omega, h1]
  rw [← Nat.mod_add_mod, h2, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h
  omega

def cost (d : Nat) (s : List Nat) := min d (hits d 0 s) + min d (shadow d s)

theorem cost_step (d t : Nat) (s : List Nat) (hle : shadow d s ≤ hits d 0 s) :
    cost d (t::s) ≤ cost d s+1 := by
  unfold cost
  rw [hits, shadow]
  by_cases hi : hits d 0 s < d
  · simp only [tick]
    split <;> split
    · rename_i h1 h2
      have := disjoint_triggers hle hi h1 h2
      omega
    all_goals omega
  · simp only [tick]
    split <;> split <;> omega

theorem shadow_budget (d : Nat) (s : List Nat) :
    shadow d s ≤ hits d 0 s ∧ min d (hits d 0 s) + min d (shadow d s) ≤ s.length := by
  induction s with
  | nil => simp [shadow, hits]
  | cons t s ih =>
    have he := cost_step d t s ih.1
    refine ⟨?_, ?_⟩
    · rw [shadow, hits]
      have := tick_ge d 0 t (hits d 0 s)
      omega
    · unfold cost at he
      rw [List.length_cons]
      omega

theorem Robust.shadow_lower {d : Nat} {w : Word} (h : Robust d w) (hd : 2 ≤ d) :
    d ≤ shadow d (slots w) := by
  rcases shadow_attained (slots w) d with he | ⟨l, r, t, ht, he⟩
  · have := (reset_iff hd w).mp h.1
    unfold Good at this; omega
  · have := h.drop_good hd l r t ht
    unfold Good at this; omega

theorem Robust.slots_lower {d : Nat} {w : Word} (h : Robust d w) (hd : 2 ≤ d) :
    2*d ≤ (slots w).length := by
  have hs := h.shadow_lower hd
  have := shadow_budget d (slots w)
  omega

/-!
  Rigidity under rotation omissions. The (d-1)st indexed upper trigger
  in an intact run marks a cut where moving one step costs a lower hit.
-/

/-- The two interlaced sets of compulsory slots. -/
def Core (d : Nat) (s : List Nat) : Prop :=
  (∀ i, i < d → i*d ∈ s) ∧ (∀ i, 1 ≤ i → i ≤ d → i*d+1 ∈ s)

/-- A slot in residue class 1 would raise the lower boundary. -/
def Clean (d : Nat) (s : List Nat) : Prop := ∀ t, t ∈ s → t % (d+1) ≠ 1

def Pattern (d : Nat) (w : Word) : Prop := Core d (slots w) ∧ Clean d (slots w)

theorem residue_two {d t : Nat} (hd : 2 ≤ d) (ht : (t+(d-1)) % (d+1) = 0) :
    t % (d+1) = 2 := by
  have hm : t % (d+1) < d+1 := Nat.mod_lt t (by omega)
  rw [← Nat.mod_add_mod] at ht
  by_cases h : t % (d+1) + (d-1) < d+1
  · rw [Nat.mod_eq_of_lt h] at ht; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at ht
    omega

theorem shift_two {d t : Nat} (hd : 2 ≤ d) (ht : t % (d+1) = 2) :
    2 ≤ t ∧ (t-1) % (d+1) = 1 := by
  have hle := Nat.mod_le t (d+1)
  have h1 : ((t-1) % (d+1) + 1) % (d+1) = 2 := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), ht]
  have hm : (t-1) % (d+1) < d+1 := Nat.mod_lt _ (by omega)
  by_cases h : (t-1) % (d+1) + 1 < d+1
  · rw [Nat.mod_eq_of_lt h] at h1; omega
  · rw [show (t-1) % (d+1) + 1 = d+1 by omega, Nat.mod_self] at h1; omega

theorem square_residue {d : Nat} (hd : 2 ≤ d) : (d*d) % (d+1) = 1 := by
  have h : (d-1)*d + d = d*d := by
    rw [← Nat.succ_mul, show (d-1).succ = d by omega]
  have h' : d*d = 1 + (d-1)*(d+1) := by rw [Nat.mul_succ]; omega
  rw [h', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem terminal_trigger {d : Nat} {s : List Nat} (hd : 2 ≤ d) (hs : Ordered s)
    (hg : Good d s) :
    ∃ t ∈ s, (d-1)*d ≤ t ∧ t % (d+1) = 2 := by
  unfold Good at hg
  obtain ⟨t, ht, hmod, hl, _⟩ := speed hs (show d-1+1 ≤ hits d 0 s by omega)
  exact ⟨t, ht, hl, residue_two hd hmod⟩

theorem cutting_cost {d k t : Nat} {s : List Nat} (hd : 2 ≤ d) (ht : t ∈ s)
    (hm : t % (d+1) = 2) (hk : k ≤ t) (hg : Good d (s.map (cut k))) :
    d+1 ≤ hits d 0 (s.map (cut k)) := by
  have hu : t-1 ∈ s.map (cut k) :=
    List.mem_map.mpr ⟨t, ht, ite_eq_right (by omega : ¬ t < k)⟩
  have := first_hit hu (shift_two hd hm).2
  unfold Good at hg
  omega

theorem Robust.turns_lower {d : Nat} {w : Word} (h : Robust d w) (hd : 2 ≤ d) :
    d*d+1 ≤ turns w := by
  obtain ⟨t, ht, _, hm⟩ := terminal_trigger hd (slots_ordered w) ((reset_iff hd w).mp h.1)
  have hw := slots_bounded w t ht
  have ht1 := (shift_two hd hm).1
  have hg := h.cut_good hd 1 (by omega) (by omega)
  have hu := cutting_cost hd ht hm (by omega) hg
  have := speed_bound (cut_ordered (slots_ordered w) 1)
    (cut_bounded (slots_bounded w) (by omega)) hu
  omega

theorem Robust.length_lower {d : Nat} {w : Word} (h : Robust d w) (hd : 2 ≤ d) :
    (d+1)*(d+1) ≤ w.length := by
  have := h.slots_lower hd
  have := h.turns_lower hd
  rw [length_eq, Nat.succ_mul, Nat.mul_succ]
  omega

/-- Below the first full delay, a cut before the terminal trigger forces
    every rung of the longer ladder to be occupied in the cut word. -/
theorem forced_after_cut {d k t : Nat} {w : Word} (hd : 2 ≤ d) (h : Robust d w)
    (ha : turns w ≤ d*d+d+1) (ht : t ∈ slots w) (hm : t % (d+1) = 2)
    (hk : 1 ≤ k) (hkt : k ≤ t) :
    ∀ i, i ≤ d → i*d ∈ (slots w).map (cut k) := by
  have hw := Nat.le_trans hkt (slots_bounded w _ ht)
  have hu := cutting_cost hd ht hm hkt (h.cut_good hd k hk hw)
  obtain ⟨u, hu', _, _, hall⟩ := speed (cut_ordered (slots_ordered w) k) hu
  have := cut_bounded (slots_bounded w) hw u hu'
  exact hall (by omega)

theorem Robust.core {d : Nat} {w : Word} (h : Robust d w) (hd : 2 ≤ d)
    (ha : turns w ≤ d*d+d+1) : Core d (slots w) := by
  obtain ⟨t, ht, hl, hm⟩ := terminal_trigger hd (slots_ordered w) ((reset_iff hd w).mp h.1)
  have ht2 := (shift_two hd hm).1
  constructor
  · intro i hi
    have hil := Nat.mul_le_mul_right d (show i ≤ d-1 by omega)
    by_cases he : i*d = t
    · rw [he]; exact ht
    have hgap : i*d + 1 < t := by
      by_cases hi' : i+1 ≤ d-1
      · have h' := Nat.mul_le_mul_right d hi'
        rw [Nat.succ_mul] at h'
        omega
      · have hi'' : i = d-1 := by omega
        have hmod : (i*d) % (d+1) = 2 := by
          apply residue_two hd
          rw [← hi'']; exact trigger_mod d i
        by_cases h1 : t = i*d + 1
        · rw [h1, ← Nat.mod_add_mod, hmod] at hm
          by_cases h2 : d = 2
          · rw [h2] at hm; contradiction
          · rw [Nat.mod_eq_of_lt (by omega)] at hm; omega
        · omega
    obtain ⟨u, hu, hh⟩ := List.mem_map.mp
      (forced_after_cut hd h ha ht hm (by omega : 1 ≤ t) (Nat.le_refl _) i (by omega))
    unfold cut at hh
    split at hh
    · rw [← hh]; exact hu
    · omega
  · intro i hi hid
    obtain ⟨u, hu, hh⟩ := List.mem_map.mp
      (forced_after_cut hd h ha ht hm (Nat.le_refl 1) (by omega) i hid)
    have hp := Nat.mul_le_mul_right d hi
    rw [Nat.one_mul] at hp
    unfold cut at hh
    split at hh
    · omega
    · rw [show i*d+1 = u by omega]; exact hu

theorem Robust.clean {d : Nat} {w : Word} (h : Robust d w) (hd : 2 ≤ d)
    (ha : turns w ≤ d*d+d) : Clean d (slots w) := by
  intro t ht hm
  have hw := (reset_iff hd w).mp h.1
  have hl := first_hit ht hm
  unfold Good at hw
  obtain ⟨u, hu, _, _, hall⟩ := speed (slots_ordered w) (show d+1 ≤ hits d 0 (slots w) by omega)
  have hub := slots_bounded w u hu
  have hd2 := hall (by omega) d (Nat.le_refl _)
  have hp := (h.core hd (by omega)).1 (d-1) (by omega)
  have hd1 : (d-1)*d+d = d*d := by rw [← Nat.succ_mul, show (d-1).succ = d by omega]
  have hp2 := residue_two hd (trigger_mod d (d-1))
  have hshift := shift_two hd hp2
  let f := fun i => if i = 0 then (d-1)*d-1 else d*d-1
  have h2 : 2 ≤ hits d 1 ((slots w).map (cut 1)) := by
    apply ladder (f := f) (cut_ordered (slots_ordered w) 1)
    · intro i j hij hj
      rw [show i = 0 by omega, show j = 1 by omega]
      simp only [f, ↓reduceIte, Nat.one_ne_zero]
      omega
    intro i hi
    have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl | rfl
    · exact ⟨List.mem_map.mpr ⟨_, hp, ite_eq_right (by omega : ¬ (d-1)*d < 1)⟩, hshift.2⟩
    · refine ⟨List.mem_map.mpr ⟨_, hd2, ite_eq_right (by omega : ¬ d*d < 1)⟩, ?_⟩
      change (d*d-1+1) % (d+1) = 1
      rw [Nat.sub_add_cancel (by omega), square_residue hd]
  have ht1 := slots_bounded w _ hd2
  have hg := h.cut_good hd 1 (Nat.le_refl _) (by omega)
  unfold Good at hg
  have hbad := speed_bound (cut_ordered (slots_ordered w) 1)
    (cut_bounded (slots_bounded w) (by omega)) (show d+1+1 ≤ hits d 0 ((slots w).map (cut 1)) by omega)
  rw [Nat.succ_mul] at hbad
  omega

end Circular
