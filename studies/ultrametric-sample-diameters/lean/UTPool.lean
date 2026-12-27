import UTData

/-! # Abstract inventories and live internal ranks -/

namespace TreeD
open Finset

abbrev Stock := ℕ → ℕ
abbrev Pool := ℕ → Finset ℕ
abbrev Choice := Finset ℕ × Finset ℕ
abbrev History := List Choice

/-- Singleton children have no internal rank. A tied pair is unordered. -/
def takeA (p : Merge) := if p.1 = 1 then 0 else if p.1 = p.2 then 2 else 1
def takeB (p : Merge) := if p.2 = 1 ∨ p.1 = p.2 then 0 else 1
def need (p : Merge) := takeA p + takeB p

def Ready (s : Stock) (p : Merge) :=
  Ordered p ∧ takeA p ≤ s p.1 ∧ takeB p ≤ s p.2

def factor (s : Stock) (p : Merge) :=
  (s p.1).choose (takeA p) * (s p.2).choose (takeB p)

def step (s : Stock) (p : Merge) : Stock := fun z =>
  if z = p.1 + p.2 then s z + 1 else
  if z = p.1 then s z - takeA p else
  if z = p.2 then s z - takeB p else s z

def legal (s : Stock) : Schedule → Prop
  | [] => True
  | p::T => Ready s p ∧ legal (step s p) T

def endStock (s : Stock) : Schedule → Stock
  | [] => s
  | p::T => endStock (step s p) T

def weight (s : Stock) : Schedule → ℕ
  | [] => 1
  | p::T => factor s p * weight (step s p) T

def blank : Stock := fun _ => 0
def start : Pool := fun _ => ∅

def stack (a m : ℕ) : Stock := fun z => if z = a ∧ 1 < a then m else 0

/-- A complete binary merge schedule with n leaves, including the empty
schedule on a single leaf. -/
def Complete (n : ℕ) (T : Schedule) :=
  T.length + 1 = n ∧ legal blank T ∧ endStock blank T = stack n 1 ∧
  ∀ p ∈ T, p.1+p.2 ≤ n

def options (P : Pool) (p : Merge) : Finset Choice :=
  powersetCard (takeA p) (P p.1) ×ˢ powersetCard (takeB p) (P p.2)

def advance (P : Pool) (t : ℕ) (p : Merge) (D : Choice) : Pool := fun z =>
  if z = p.1 + p.2 then insert t (P z) else
  if z = p.1 then P z \ D.1 else
  if z = p.2 then P z \ D.2 else P z

/-- Each entry records the ranks of the previously formed subtrees used at
that merge, grouped by child size. Missing children are leaves. -/
def histories (P : Pool) (t : ℕ) : Schedule → Finset History
  | [] => {[]}
  | p::T => (options P p).biUnion fun D =>
    (histories (advance P t p D) (t+1) T).image (List.cons D)

def trees (T : Schedule) := histories start 1 T

def Tracks (P : Pool) (s : Stock) (t : ℕ) :=
  ∀ z, (P z).card = s z ∧ ∀ j ∈ P z, j < t

theorem ordered_all {s : Stock} {T : Schedule} (h : legal s T) :
    ∀ p ∈ T, Ordered p := by
  induction T generalizing s with
  | nil => simp
  | cons p T ih =>
    rw [legal] at h
    exact List.forall_mem_cons.mpr ⟨h.1.1,ih h.2⟩

theorem positive {s : Stock} {T : Schedule} (h : legal s T) : 0 < weight s T := by
  induction T generalizing s with
  | nil => exact Nat.zero_lt_one
  | cons p T ih =>
    rw [legal] at h
    exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos h.1.2.1) (Nat.choose_pos h.1.2.2))
      (ih h.2)

theorem tracking {s : Stock} {P : Pool} {p : Merge} {t : ℕ} {D : Choice}
    (hp : Tracks P s t) (hd : D ∈ options P p) :
    Tracks (advance P t p D) (step s p) (t+1) := by
  obtain ⟨h1,h2⟩ := mem_product.mp hd
  obtain ⟨ha,ha'⟩ := mem_powersetCard.mp h1
  obtain ⟨hb,hb'⟩ := mem_powersetCard.mp h2
  intro z
  obtain ⟨he,hl⟩ := hp z
  unfold advance step
  split
  · have hn : t ∉ P z := fun hm => (hl _ hm).false
    rw [card_insert_of_notMem hn,he]
    refine ⟨rfl,fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hv
    · omega
    · exact Nat.lt_succ_of_lt (hl _ hv)
  split
  · next eq =>
      subst z
      rw [card_sdiff_of_subset ha,ha',he]
      exact ⟨rfl,fun j hj => Nat.lt_succ_of_lt (hl j (mem_sdiff.mp hj).1)⟩
  split
  · next eq =>
      subst z
      rw [card_sdiff_of_subset hb,hb',he]
      exact ⟨rfl,fun j hj => Nat.lt_succ_of_lt (hl j (mem_sdiff.mp hj).1)⟩
  exact ⟨he,fun j hj => Nat.lt_succ_of_lt (hl j hj)⟩

theorem count_options {s : Stock} {P : Pool} {t : ℕ}
    (hp : Tracks P s t) (p : Merge) : (options P p).card = factor s p := by
  rw [options,card_product,card_powersetCard,card_powersetCard,(hp p.1).1,(hp p.2).1,factor]

end TreeD
