import OneLoop
noncomputable section
open scoped Classical
open Submodule Module
namespace Ramification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Unpunctured affine prescriptions for a block of unrestricted handle loops. -/
def compatible (bs : List (Band k V)) (xs : List V) : Prop :=
  List.Forall₂ (fun b x => x - b.pole ∈ b.room) bs xs

def nested (bs : List (Band k V)) : Prop :=
  bs.Pairwise fun b c => b.room ≤ c.room

def agrees (H B : Plane k V) (bs : List (Band k V)) : Prop :=
  ∀ b ∈ bs, H ⊔ b.room = B ⊔ b.room

def debt (B : Plane k V) : List (Band k V) → ℕ
  | [] => 0
  | b :: bs => compulsory B b + debt (adjoin B b.pole) bs

def upper (B : Plane k V) (r : ℕ) : List (Band k V) → ℕ
  | [] => r
  | b :: bs => upper (adjoin B b.pole) (topStep B b r) bs

def attainable (H : Plane k V) (bs : List (Band k V)) (r : ℕ) : Prop :=
  ∃ xs, compatible bs xs ∧ ht (aggregate H xs) = r

theorem upper_mono (B : Plane k V) (bs : List (Band k V)) :
    Monotone (fun r => upper B r bs) := by
  induction bs generalizing B with
  | nil => exact fun _ _ h => h
  | cons b _ ih =>
    intro r s h
    change upper _ _ _ ≤ upper _ _ _
    rw [upper, upper]
    exact ih _ (min_le_min (Nat.succ_le_succ h) le_rfl)

theorem agrees_tail {H B : Plane k V} {b : Band k V} {bs : List (Band k V)}
    (hn : nested (b :: bs)) (ha : agrees H B (b :: bs))
    {x : V} (hx : x - b.pole ∈ b.room) :
    agrees (adjoin H x) (adjoin B b.pole) bs := by
  intro c hc
  have h : x - b.pole ∈ c.room := (List.pairwise_cons.mp hn).1 _ hc hx
  rw [adjoin_coset h, adjoin_exchange, ha c (by simp [hc]), adjoin_exchange]

theorem attainable_cons (H : Plane k V) (b : Band k V) (bs : List (Band k V)) (r : ℕ) :
    attainable H (b :: bs) r ↔
      ∃ x : V, x - b.pole ∈ b.room ∧ attainable (adjoin H x) bs r := by
  constructor
  · rintro ⟨xs, hc, h⟩
    cases hc with
    | cons hx hx' => exact ⟨_, hx, _, hx', h⟩
  · rintro ⟨x, hx, xs, hc, h⟩
    exact ⟨x :: xs, .cons hx hc, h⟩

theorem debt_realized [Fintype V] (H B : Plane k V) (bs : List (Band k V))
    (hn : nested bs) (ha : agrees H B bs) :
    attainable H bs (ht H + debt B bs) := by
  induction bs generalizing H B with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons b bs ih =>
    have e := ha b (by simp)
    obtain ⟨x, hx, h⟩ := (one_loop H B b e _).mpr ⟨le_rfl, step_interval H B b e⟩
    apply (attainable_cons _ _ _ _).mpr
    refine ⟨x, hx, ?_⟩
    rw [debt, ← add_assoc, ← floorStep, ← h]
    exact ih _ _ (List.pairwise_cons.mp hn).2 (agrees_tail hn ha hx)

theorem upper_realized [Fintype V] (H B : Plane k V) (bs : List (Band k V))
    (hn : nested bs) (ha : agrees H B bs) :
    attainable H bs (upper B (ht H) bs) := by
  induction bs generalizing H B with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons b bs ih =>
    have e := ha b (by simp)
    obtain ⟨x, hx, h⟩ := (one_loop H B b e _).mpr ⟨step_interval H B b e, le_rfl⟩
    apply (attainable_cons _ _ _ _).mpr
    refine ⟨x, hx, ?_⟩
    rw [upper, ← h]
    exact ih _ _ (List.pairwise_cons.mp hn).2 (agrees_tail hn ha hx)

end Ramification
