import Layers

namespace Slow

/-- Piles agree up to a given horizon, including which piles have reached it. -/
def Same (d : Nat) (x y : List Nat) :=
  List.Forall₂ (fun a b => a=b ∨ (d≤a ∧ d≤b)) x y

variable {x y z : List Nat} {k m d r : Nat}

theorem Same.symm (h : Same d x y) : Same d y x := by
  induction h with
  | nil => exact .nil
  | cons t _ ih => exact .cons (by grind) ih

theorem Same.shorter (h : Same d x y) (l : m≤d) : Same m x y := by
  induction h with
  | nil => exact .nil
  | cons t _ ih => exact .cons (by omega) ih

theorem Same.respond (t : Same (d+1) x y) (h : Step k x z) :
    ∃ w, Step k y w ∧ Same d z w := by
  induction h generalizing y with
  | nil =>
    cases t
    exact ⟨[],.nil,.nil⟩
  | skip a _ ih =>
    cases t with
    | @cons _ b _ _ f g =>
      obtain ⟨w,l,s⟩ := ih g
      exact ⟨b::w,.skip b l,.cons (by omega) s⟩
  | take a _ ih =>
    cases t with
    | @cons _ b _ _ f g =>
      obtain ⟨w,l,s⟩ := ih g
      cases b with
      | zero => omega
      | succ b => exact ⟨b::w,.take b l,.cons (by omega) s⟩

theorem same_layer (t : Same d x y) : layer k d x ↔ layer k d y := by
  induction d generalizing x y with
  | zero => simp [layer]
  | succ d ih =>
    rw [layer,layer]
    constructor
    · rintro f z ⟨hk,h⟩ u
      obtain ⟨w,l,s⟩ := t.symm.respond h
      exact f w ⟨hk,l⟩ ((ih s).mp u)
    · rintro f z ⟨hk,h⟩ u
      obtain ⟨w,l,s⟩ := t.respond h
      exact f w ⟨hk,l⟩ ((ih s).mp u)

theorem lift_below (t : Below y x) (h : Step k y z) : ∃ w, Step k x w ∧ Below z w := by
  induction h generalizing x with
  | nil =>
    cases t
    exact ⟨[],.nil,.nil⟩
  | skip a _ ih =>
    cases t with
    | @cons _ b _ _ f g =>
      obtain ⟨w,l,s⟩ := ih g
      exact ⟨b::w,.skip b l,.cons f s⟩
  | take a _ ih =>
    cases t with
    | @cons _ b _ _ f g =>
      obtain ⟨w,l,s⟩ := ih g
      cases b with
      | zero => omega
      | succ b => exact ⟨b::w,.take b l,.cons (by omega) s⟩

theorem coupled (t : Below y x) (e : Same (d+1) x y) (h : Step k x z) :
    ∃ w, Step k y w ∧ Below w z ∧ Same d z w := by
  induction h generalizing y with
  | nil =>
    cases t
    exact ⟨[],.nil,.nil,.nil⟩
  | skip a _ ih =>
    cases t with
    | @cons b _ _ _ f g =>
      cases e with
      | cons s v =>
        obtain ⟨w,l,q,r⟩ := ih g v
        exact ⟨b::w,.skip b l,.cons f q,.cons (by omega) r⟩
  | take a _ ih =>
    cases t with
    | @cons b _ _ _ f g =>
      cases e with
      | cons s v =>
        obtain ⟨w,l,q,r⟩ := ih g v
        cases b with
        | zero => omega
        | succ b => exact ⟨b::w,.take b l,.cons (by omega) q,.cons (by omega) r⟩

theorem coupled_rev (t : Below y x) (e : Same (d+1) x y) (h : Step k y z) :
    ∃ w, Step k x w ∧ Below z w ∧ Same d w z := by
  induction h generalizing x with
  | nil =>
    cases t
    exact ⟨[],.nil,.nil,.nil⟩
  | skip a _ ih =>
    cases t with
    | @cons _ b _ _ f g =>
      cases e with
      | cons s v =>
        obtain ⟨w,l,q,r⟩ := ih g v
        exact ⟨b::w,.skip b l,.cons f q,.cons (by omega) r⟩
  | take a _ ih =>
    cases t with
    | @cons _ b _ _ f g =>
      cases e with
      | cons s v =>
        obtain ⟨w,l,q,r⟩ := ih g v
        cases b with
        | zero => omega
        | succ b => exact ⟨b::w,.take b l,.cons (by omega) q,.cons (by omega) r⟩

/-- A one-sided refinement at the horizon itself. At the last ply, truncation
    can turn a position into a sink. Every earlier move has a matching response. -/
theorem beyond (t : Below y x) (e : Same m x y) :
    (m%2=0 → layer k (m+1) x → layer k (m+1) y) ∧
    (m%2=1 → layer k (m+1) y → layer k (m+1) x) := by
  induction m generalizing x y with
  | zero =>
    constructor
    · rw [layer,layer]
      rintro _ f z ⟨hk,h⟩ _
      obtain ⟨w,l,_⟩ := lift_below t h
      exact f w ⟨hk,l⟩ (by rw [layer];trivial)
    · omega
  | succ m ih =>
    simp only [layer.eq_2 k _ (m+1)]
    constructor
    · rintro p f z ⟨hk,h⟩ u
      obtain ⟨w,l,q,r⟩ := coupled_rev t e h
      exact f w ⟨hk,l⟩ ((ih q r).2 (by omega) u)
    · rintro p f z ⟨hk,h⟩ u
      obtain ⟨w,l,q,r⟩ := coupled t e h
      exact f w ⟨hk,l⟩ ((ih q r).1 (by omega) u)

theorem stable (t : Below y x) (e : Same m x y) (h : remoteness k x = m) :
    remoteness k y = m := by
  let r := m/2
  rcases Nat.mod_two_eq_zero_or_one m with p|p
  · have a := (beyond (k:=k) t e).1 p
    have b : evenSeen k r x ↔ evenSeen k r y := by
      unfold evenSeen
      exact and_congr_right fun _ => same_layer (e.shorter (by dsimp [r]; omega))
    rw [show m=2*r by dsimp [r];omega, even_rank] at h ⊢
    rw [evenSeen,show 2*(r+1)-1=m+1 by dsimp [r];omega] at h ⊢
    exact ⟨⟨h.1.1,a h.1.2⟩,fun z => h.2 (b.mpr z)⟩
  · have a := (beyond (k:=k) t e).2 p
    have b : oddFree k r x ↔ oddFree k r y :=
      same_layer (e.shorter (by dsimp [r]; omega))
    rw [show m=2*r+1 by dsimp [r];omega,odd_rank] at h ⊢
    unfold oddFree at h ⊢
    rw [show 2*(r+1)=m+1 by dsimp [r];omega] at h ⊢
    exact ⟨b.mp h.1,fun z => h.2 (a z)⟩

theorem truncate (h : remoteness k x = m) :
    remoteness k (x.map (min m)) = m := by
  refine stable ?_ ?_ h
  · clear h
    induction x with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (min_le_right ..) ih
  · clear h
    induction x with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (by omega) ih

theorem ceiling (h : Critical k m x) : ∀ a ∈ x, a ≤ m := by
  have t : Below (x.map (min m)) x := by
    clear h
    induction x with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (min_le_right ..) ih
  have u := h.2 _ t (truncate h.1)
  rw [←u]
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact min_le_left ..

end Slow
