import Growth

/-! A threshold test by exact realization and arbitrary bounded deletions. -/

namespace Spectrum

open Finset

/-- A family with every frequency strictly below a/b. Both definitions use the
flag u to request regularity when true and to allow all families when false. -/
def Below (u : Bool) (a b : ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (F : Finset (Finset α)) (r : ℕ),
    Nonempty α ∧ Profile u F r ∧ ∀ x, b * degree F x < a * F.card

/-- A separating family with maximum frequency exactly a/b with stable traces up to radius k. -/
def ExactAt (u : Bool) (a b k : ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (F : Finset (Finset α)) (r : ℕ),
    Stable u F r k ∧ Separating F ∧
      (∀ x, b * degree F x ≤ a * F.card) ∧ ∃ x, b * degree F x = a * F.card

variable {u : Bool} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {F : Finset (Finset α)} {a b r k : ℕ}

theorem Below.realize (h : Below u a b) (hab : a < b) (k : ℕ) : ExactAt u a b k := by
  obtain ⟨α,_,_,F,r,_,hF,hlt⟩ := h
  obtain ⟨x,hx⟩ := hF.hit
  have hcount : degree F x + r = F.card := by
    rw [← hx, degree]; exact card_filter_add_card_filter_not _
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < c := by omega
  have hgap : c*F.card < b*r := by
    have he := congrArg (b * ·) hcount
    have he' := congrArg (· * F.card) hc
    nlinarith [hlt x]
  have hm : 2 ≤ F.card := by
    have hr : 0 < r := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hgap)
    have := hF.positive x
    omega
  have hP : Possible u (Fintype.card α) F.card r := ⟨α,_,_,F,rfl,rfl,hF⟩
  obtain ⟨N,M,R,hbuilt,he⟩ :=
    hP.exact (Fintype.card_pos_iff.mpr ⟨x⟩) hm hpos hgap k
  obtain ⟨β,_,_,G,rfl,rfl,hG⟩ := hbuilt
  have h2 := congrArg (· * G.card) hc
  have key (y : β) : b * degree G y + b * (G.filter (fun S => y ∉ S)).card = b * G.card := by
    rw [← mul_add, degree,card_filter_add_card_filter_not]
  refine ⟨β,_,_,G,R,hG,hG.all.separating,?_,?_⟩
  · intro y
    have hb := Nat.mul_le_mul_left b (hG.reg.lower y)
    nlinarith [key y]
  · obtain ⟨y,hy⟩ := hG.reg.hit
    refine ⟨y,?_⟩
    have hy' := key y
    rw [hy] at hy'
    nlinarith

/-- Exact integer/ change for every surviving point, with deduplication. -/
theorem Stable.drop (h : Stable u F r k) {t : ℕ} (e : β → α) (he : Function.Injective e)
    (ht : Fintype.card β + t = Fintype.card α) (hk : t ≤ k) :
    Profile u (trace e F) r ∧ Separating (trace e F) ∧
    (trace e F).card + t = F.card ∧
    ∀ y, degree (trace e F) y + t = degree F (e y) := by
  obtain ⟨hr,hc,hs,ho⟩ := h.restrict e he (by omega)
  refine ⟨hr,hc.separating,by omega,?_⟩
  intro y
  have h1 := card_filter_add_card_filter_not (s := F) (fun S => e y ∈ S)
  have h2 := card_filter_add_card_filter_not (s := trace e F) (fun S => y ∈ S)
  rw [ho y] at h2
  unfold degree
  omega

/-- The gap below the target is at least (b-a)t in cross-multiplied units. -/
theorem Stable.gap (h : Stable u F r k) (hab : a < b)
    (hf : ∀ x, b * degree F x ≤ a * F.card)
    {t : ℕ} (e : β → α) (he : Function.Injective e)
    (ht : Fintype.card β + t = Fintype.card α) (hk : t ≤ k) (y : β) :
    b * degree (trace e F) y + (b-a)*t ≤ a * (trace e F).card := by
  obtain ⟨_,_,hm,hd⟩ := h.drop e he ht hk
  have h1 := congrArg (a * ·) hm
  have h2 := congrArg (b * ·) (hd y)
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right t hab.le
  rw [mul_add] at h1 h2
  have := hf (e y)
  omega

theorem Stable.attained (h : Stable u F r k) (hab : a < b)
    (hf : ∃ x, b * degree F x = a * F.card)
    (hub : ∀ x, b * degree F x ≤ a * F.card)
    {t : ℕ} (e : β → α) (he : Function.Injective e)
    (ht : Fintype.card β + t = Fintype.card α) (hk : t ≤ k) :
    ∃ y, b * degree (trace e F) y + (b-a)*t = a * (trace e F).card := by
  obtain ⟨hr,_,hm,hd⟩ := h.drop e he ht hk
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := hr.hit
  have hy' : degree (trace e F) y + r = (trace e F).card := by
    rw [← hy, degree,card_filter_add_card_filter_not]
  have hx' : degree F x + r ≤ F.card := by
    have hl := h.reg.lower x
    have hc := card_filter_add_card_filter_not (s := F) (fun S => x ∈ S)
    unfold degree
    omega
  refine ⟨y,le_antisymm (h.gap hab hub e he ht hk y) ?_⟩
  have hl := Nat.mul_le_mul_left b (show degree F x ≤ degree (trace e F) y + t by omega)
  have hat := congrArg (a * ·) hm
  rw [mul_add] at hl hat
  rw [Nat.sub_mul]
  omega

theorem ExactAt.lower (h : ExactAt u a b k) (hab : a < b) (hk : 0 < k) : Below u a b := by
  obtain ⟨α,_,_,F,r,hF,_,hf,_⟩ := h
  have hr := hF.room
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card α by omega)
  let D : Finset α := univ.erase x
  let e : ↥D → α := Subtype.val
  have he : Function.Injective e := Subtype.val_injective
  have ht : Fintype.card ↥D + 1 = Fintype.card α := by
    rw [Fintype.card_coe, show D = univ.erase x from rfl,
      card_erase_of_mem (mem_univ x), card_univ]
    omega
  have hn : Nonempty ↥D := Fintype.card_pos_iff.mp (by omega)
  refine ⟨↥D,_,_,trace e F,r,hn,(hF.drop e he ht hk).1,?_⟩
  intro y
  have := hF.gap hab hf e he ht hk y
  rw [mul_one] at this
  omega

/-- The radius can be fixed in advance, independently of the seed. -/
theorem threshold_iff (hab : a < b) (hk : 0 < k) : Below u a b ↔ ExactAt u a b k :=
  ⟨fun h => h.realize hab k, fun h => h.lower hab hk⟩

/-- The regular version of Frankl's assertion, on nonempty full support. -/
def RegularFrankl : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α]
    (F : Finset (Finset α)) (r : ℕ), Regular F r → ∃ x, F.card ≤ 2 * degree F x

theorem regular_frankl_iff (hk : 0 < k) :
    RegularFrankl ↔ ¬ ExactAt true 1 2 k := by
  rw [← threshold_iff (by decide : 1 < 2) hk]
  constructor
  · intro h hbad
    obtain ⟨α,_,_,F,r,hn,hF,hd⟩ := hbad
    obtain ⟨x,hx⟩ := h α F r hF
    have := hd x
    omega
  · intro h α _ _ hn F r hF
    by_contra hnone
    apply h
    refine ⟨α,_,_,F,r,hn,hF,?_⟩
    intro x
    have hx : ¬ F.card ≤ 2 * degree F x := fun hx => hnone ⟨x,hx⟩
    omega

theorem balanced_drop (h : Stable u F r k) (hf : ∀ x, 2 * degree F x = F.card)
    {t : ℕ} (e : β → α) (he : Function.Injective e)
    (ht : Fintype.card β + t = Fintype.card α) (hk : t ≤ k) (y : β) :
    2 * degree (trace e F) y + t = (trace e F).card := by
  obtain ⟨_,_,hm,hd⟩ := h.drop e he ht hk
  have := hd y
  have := hf (e y)
  omega

/-- A concrete seed. -/
theorem binary : Regular ({∅, univ} : Finset (Finset (Fin 1))) 1 := by
  constructor
  · decide
  · decide
  · decide
  · decide
  · decide

theorem above_half (hab : a < b) (ha : b < 2*a) (k : ℕ) : ExactAt true a b k := by
  apply Below.realize _ hab
  refine ⟨Fin 1,_,_,{∅,univ},1,inferInstance,binary,?_⟩
  intro x
  have hm : ({∅,univ} : Finset (Finset (Fin 1))).card = 2 := by decide
  have hd := Profile.count binary x
  rw [hm] at hd ⊢
  rw [show degree ({∅,univ} : Finset (Finset (Fin 1))) x = 1 by omega]
  omega

end Spectrum
