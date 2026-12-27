import Frontier
import Mathlib.Data.Fintype.BigOperators

/-! An exact representation by finite collections of threshold events. -/
namespace Rent
open Finset

variable {V : Type} {C : V → V → ℤ} {a b : V → ℤ}

abbrev Event (a b : V → ℤ) := (i : V) × ↥(Ioc (a i) (b i))

def forces (C : V → V → ℤ) (e f : Event a b) : Prop := f.2.val + C e.1 f.1 ≤ e.2.val

def bit (x : V → ℤ) (e : Event a b) : ℤ :=
  if e.2.val ≤ x e.1 then 1 else 0

def Binary {I : Type} (R : I → I → Prop) (z : I → ℤ) : Prop :=
  (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ ∀ i j, R i j → z i ≤ z j

theorem forces_refl (hc : Closed C) (e : Event a b) : forces C e e := by
  simp [forces,hc.1]

theorem forces_trans (hc : Closed C) (e f g : Event a b)
    (h : forces C e f) (h' : forces C f g) : forces C e g := by
  have := hc.2 e.1 f.1 g.1
  unfold forces at *
  omega

theorem encode {x : V → ℤ} (hx : Supports C x) :
    Binary (forces (a := a) (b := b) C) (bit x) := by
  constructor
  · intro i
    unfold bit
    split <;> omega
  · intro i j hij
    have := hx i.1 j.1
    unfold forces at hij
    unfold bit
    split_ifs <;> omega

theorem prefix_value (hc : Closed C) (hab : a ≤ b) {z : Event a b → ℤ}
    (hz : Binary (forces C) z) (i : V) : ∃ t, a i ≤ t ∧ t ≤ b i ∧
    ∀ k : ↥(Ioc (a i) (b i)), (if k.val ≤ t then (1 : ℤ) else 0) = z ⟨i,k⟩ := by
  classical
  let K := (univ : Finset ↥(Ioc (a i) (b i))).filter (fun k => z ⟨i,k⟩ = 1)
  let S := insert (a i) (K.image Subtype.val)
  have hn : S.Nonempty := ⟨_,mem_insert_self ..⟩
  let t := S.max' hn
  have ht : t = a i ∨ ∃ k ∈ K, k.val = t := by
    simpa only [S,mem_insert,mem_image] using (show t ∈ S from max'_mem ..)
  have hhi : t ≤ b i := by
    rcases ht with he | ⟨k,_,hk⟩
    · rw [he]; exact hab i
    · rw [← hk]; exact (mem_Ioc.mp k.property).2
  refine ⟨t,le_max' S _ (mem_insert_self ..),hhi,?_⟩
  intro k
  have := hz.1 ⟨i,k⟩
  split
  next h =>
    rcases ht with he | ⟨j,hj,hj'⟩
    · have := (mem_Ioc.mp k.property).1
      omega
    · have hf : forces C (a := a) (b := b) ⟨i,j⟩ ⟨i,k⟩ := by
        change k.val + C i i ≤ j.val
        rw [hc.1]; omega
      have hs := hz.2 _ _ hf
      have := (mem_filter.mp hj).2
      omega
  next h =>
    by_contra hne
    have h1 : z ⟨i,k⟩ = 1 := by omega
    exact h (le_max' S _ (mem_insert_of_mem (mem_image.mpr
      ⟨k,mem_filter.mpr ⟨mem_univ _,h1⟩,rfl⟩)))

theorem decode (hc : Closed C) (ha : Supports C a) (hb : Supports C b) (hab : a ≤ b)
    {z : Event a b → ℤ} (hz : Binary (forces C) z) :
    ∃ x, Inside a b x ∧ Supports C x ∧ bit x = z := by
  choose x hx using prefix_value hc hab hz
  refine ⟨x,⟨fun i => (hx i).1,fun i => (hx i).2.1⟩,?_,?_⟩
  · intro i j
    by_contra! h
    have := ha i j
    have := hb i j
    obtain ⟨hi,hi',hi''⟩ := hx i
    obtain ⟨hj,hj',hj''⟩ := hx j
    let s : ↥(Ioc (a i) (b i)) := ⟨x i,mem_Ioc.mpr ⟨by omega,hi'⟩⟩
    let t : ↥(Ioc (a j) (b j)) := ⟨x j+1,mem_Ioc.mpr ⟨by omega,by omega⟩⟩
    have hf : forces C (a := a) (b := b) ⟨i,s⟩ ⟨j,t⟩ := by
      change x j + 1 + C i j ≤ x i
      omega
    have hs := hz.2 _ _ hf
    rw [← hi'' s,← hj'' t] at hs
    simp [s,t] at hs
  · exact funext fun ⟨i,k⟩ => (hx i).2.2 k

variable [Fintype V]

theorem event_total {x : V → ℤ} (hx : Inside a b x) :
    total (bit x : Event a b → ℤ) = total x - total a := by
  unfold total
  rw [Fintype.sum_sigma, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hl : a i ≤ x i := hx.1 i
  have hu : x i ≤ b i := hx.2 i
  let D := (univ : Finset ↥(Ioc (a i) (b i))).filter fun k => k.val ≤ x i
  have he : D.image Subtype.val = Ioc (a i) (x i) := by
    ext j
    rw [mem_image,mem_Ioc]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨(mem_Ioc.mp k.property).1,(mem_filter.mp hk).2⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨⟨j,mem_Ioc.mpr ⟨h₁,h₂.trans hu⟩⟩,mem_filter.mpr ⟨mem_univ _,h₂⟩,rfl⟩
  have hh := congrArg card he
  rw [card_image_of_injective _ Subtype.val_injective,Int.card_Ioc] at hh
  change (∑ k : ↥(Ioc (a i) (b i)), if k.val ≤ x i then (1 : ℤ) else 0) = _
  rw [sum_boole]
  change (D.card : ℤ) = _
  omega

theorem spectrum (hc : Closed C) (ha : Supports C a) (hb : Supports C b) (hab : a ≤ b)
    (T : ℤ) : Integral C a b T ↔
    ∃ z : Event a b → ℤ, Binary (forces C) z ∧ total z = T - total a := by
  constructor
  · rintro ⟨x,hx,hi,rfl⟩
    exact ⟨bit x,encode hx,event_total hi⟩
  · rintro ⟨z,hz,hd⟩
    obtain ⟨x,hi,hx,rfl⟩ := decode hc ha hb hab hz
    exact ⟨x,hx,hi,by have := event_total hi; omega⟩

end Rent
