import Atlas
noncomputable section
open scoped Classical
open Submodule Module
namespace Ramification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem ht_mono [Module.Finite k V] {H J : Plane k V} (h : H ≤ J) :
    ht H ≤ ht J := Submodule.finrank_mono h

/-- Forced increment, measured without knowing earlier voltage choices. -/
def compulsory (B : Plane k V) (b : Band k V) : ℕ :=
  if b.pole ∈ B ⊔ b.room then 0 else 1

def ceiling (B : Plane k V) (b : Band k V) : ℕ :=
  ht (adjoin B b.pole ⊔ b.room)

def floorStep (B : Plane k V) (b : Band k V) (r : ℕ) : ℕ :=
  r + compulsory B b

def topStep (B : Plane k V) (b : Band k V) (r : ℕ) : ℕ :=
  min (r+1) (ceiling B b)

variable [Fintype V]

theorem stay_iff (H B : Plane k V) (b : Band k V)
    (ha : H ⊔ b.room = B ⊔ b.room) :
    (∃ x : V, x - b.pole ∈ b.room ∧ x ∈ H) ↔ b.pole ∈ B ⊔ b.room := by
  rw [← ha, ← slice_witness]
  simp [Finset.Nonempty, mem_slice, and_comm]

theorem grow_iff (H B : Plane k V) (b : Band k V)
    (ha : H ⊔ b.room = B ⊔ b.room) :
    (∃ x : V, x - b.pole ∈ b.room ∧ x ∉ H) ↔ ht H < ceiling B b := by
  have e : ceiling B b = ht (adjoin H b.pole ⊔ b.room) := by
    rw [ceiling, adjoin_exchange, adjoin_exchange, ha]
  rw [e]
  constructor
  · rintro ⟨x, hx, h⟩
    have hu : adjoin H x ≤ adjoin H b.pole ⊔ b.room := by
      rw [← adjoin_coset hx]
      exact le_sup_left
    have hl := ht_mono hu
    rw [ht_adjoin, ite_eq_right h] at hl
    exact hl
  · intro h
    by_contra! hn
    have hp := hn b.pole (by simp)
    have hu : b.room ≤ H := by
      intro x hx
      simpa using H.sub_mem (hn (x + b.pole) (by simpa)) hp
    rw [adjoin_of_mem hp, sup_eq_left.mpr hu] at h
    exact lt_irrefl _ h

theorem one_loop (H B : Plane k V) (b : Band k V)
    (ha : H ⊔ b.room = B ⊔ b.room) (r : ℕ) :
    (∃ x : V, x - b.pole ∈ b.room ∧ ht (adjoin H x) = r) ↔
      floorStep B b (ht H) ≤ r ∧ r ≤ topStep B b (ht H) := by
  have hs := stay_iff H B b ha
  have hg := grow_iff H B b ha
  have hc : ht H ≤ ceiling B b := by
    unfold ceiling
    rw [adjoin_exchange, ← ha]
    exact ht_mono (le_sup_left.trans le_sup_left)
  unfold floorStep compulsory topStep
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [ht_adjoin]
    by_cases h : x ∈ H
    · rw [ite_eq_left h, ite_eq_left (hs.mp ⟨x, hx, h⟩)]
      omega
    · have := hg.mp ⟨x, hx, h⟩
      rw [ite_eq_right h]
      split <;> omega
  · intro h
    by_cases he : r = ht H
    · have hp : b.pole ∈ B ⊔ b.room := by split at h <;> first | assumption | omega
      obtain ⟨x, hx, hm⟩ := hs.mpr hp
      exact ⟨x, hx, by rw [adjoin_of_mem hm, he]⟩
    · have hr : r = ht H + 1 := by split at h <;> omega
      obtain ⟨x, hx, hm⟩ := hg.mpr (by omega)
      exact ⟨x, hx, by rw [ht_adjoin, ite_eq_right hm, hr]⟩

theorem step_interval (H B : Plane k V) (b : Band k V)
    (ha : H ⊔ b.room = B ⊔ b.room) :
    floorStep B b (ht H) ≤ topStep B b (ht H) := by
  have h := (one_loop H B b ha _).mp ⟨b.pole, by simp, rfl⟩
  exact h.1.trans h.2

end Ramification
