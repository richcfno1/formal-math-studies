import Voltages
noncomputable section
open scoped Classical
open Submodule Module
namespace Ramification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

structure Band (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  pole : V
  room : Plane k V
  punctured : Bool

def allowed (b : Band k V) (x : V) : Prop :=
  x - b.pole ∈ b.room ∧ (b.punctured = true → x ≠ 0)

variable [Fintype V]

def slice (a : V) (U H : Plane k V) : Finset V :=
  Finset.univ.filter fun x => x ∈ H ∧ x - a ∈ U

theorem mem_slice (a : V) (U H : Plane k V) (x : V) :
    x ∈ slice a U H ↔ x ∈ H ∧ x - a ∈ U := by simp [slice]

theorem slice_witness (a : V) (U H : Plane k V) :
    (slice a U H).Nonempty ↔ a ∈ H ⊔ U := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨h, g⟩ := (mem_slice _ _ _ _).mp hx
    exact mem_sup.mpr ⟨x, h, -(x-a), U.neg_mem g, by abel⟩
  · intro h
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup.mp h
    exact ⟨x, (mem_slice _ _ _ _).mpr ⟨hx, by simpa using U.neg_mem hy⟩⟩

theorem slice_size [Fintype k] (a : V) (U H : Plane k V) :
    (slice a U H).card =
      if a ∈ H ⊔ U then Fintype.card k ^ ht (H ⊓ U) else 0 := by
  split
  next ha =>
    obtain ⟨x, hx⟩ := (slice_witness _ _ _).mpr ha
    obtain ⟨hxH, hxU⟩ := (mem_slice _ _ _ _).mp hx
    rw [← card_plane]
    apply Finset.card_bij (fun y _ => y - x)
    · intro y hy
      obtain ⟨hyH, hyU⟩ := (mem_slice _ _ _ _).mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨H.sub_mem hyH hxH, by simpa using U.sub_mem hyU hxU⟩⟩
    · exact fun _ _ _ _ h => sub_left_injective h
    · intro y hy
      obtain ⟨hyH, hyU⟩ := (mem_inf.mp (Finset.mem_filter.mp hy).2)
      exact ⟨y+x, (mem_slice _ _ _ _).mpr ⟨H.add_mem hyH hxH,
        by rw [add_sub_assoc]; exact U.add_mem hyU hxU⟩, add_sub_cancel_right _ _⟩
  next ha =>
    exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp (mt (slice_witness _ _ _).mp ha))

def bins (b : Band k V) (H : Plane k V) : Finset V :=
  if b.punctured then (slice b.pole b.room H).erase 0 else slice b.pole b.room H

theorem mem_bins (b : Band k V) (H : Plane k V) (x : V) :
    x ∈ bins b H ↔ x ∈ H ∧ allowed b x := by
  unfold bins allowed
  split <;> simp_all [mem_slice, and_assoc, and_comm]

def deduction (b : Band k V) : ℕ :=
  if b.punctured = true ∧ b.pole ∈ b.room then 1 else 0

theorem bin_size (b : Band k V) (H : Plane k V) :
    (bins b H).card = (slice b.pole b.room H).card - deduction b := by
  unfold bins deduction
  split
  next hp =>
    by_cases h : b.pole ∈ b.room
    · rw [ite_eq_left ⟨hp, h⟩, Finset.card_erase_of_mem]
      simp [mem_slice, h]
    · rw [ite_eq_right (fun g => h g.2), Finset.erase_eq_of_notMem (by simp [mem_slice, h])]
      simp
  next hp => simp [hp]

variable [Fintype k]

def volume (b : Band k V) : ℕ :=
  Fintype.card k ^ ht b.room - deduction b

theorem full_bin (b : Band k V) : (bins b ⊤).card = volume b := by
  simp [bin_size, slice_size, volume]

def capacity (b : Band k V) (J : Plane k V) (r : ℕ) : ℕ :=
  (if b.pole ∈ J then Fintype.card k ^ (r + ht b.room - ht J) else 0) - deduction b

theorem capacity_eq (b : Band k V) (H J : Plane k V) (h : H ⊔ b.room = J) :
    (bins b H).card = capacity b J (ht H) := by
  rw [bin_size, slice_size, ht_meet, h, capacity]

end Ramification
