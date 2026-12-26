import RankTarget


noncomputable section
namespace Junction
open Submodule Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {A B C S T : Submodule K V} {p q r : Shape}


/-- The three arms have independent limits and independent rank locks. -/
structure Limit where
  remove : ℕ
  insert : ℕ
  lock : Bool
deriving Repr

def power (l : Limit) : ℤ :=
  if l.lock then 2 * min (l.remove : ℤ) (l.insert : ℤ) else (l.remove : ℤ) + l.insert

def Allowed (l : Limit) (A T : Submodule K V) : Prop :=
  Budget A T l.remove l.insert ∧ (l.lock = true → rk T = rk A)

def DistributiveTriple (A B C : Submodule K V) : Prop :=
  A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C) ∧
  B ⊓ (C ⊔ A) = (B ⊓ C) ⊔ (B ⊓ A) ∧
  C ⊓ (A ⊔ B) = (C ⊓ A) ⊔ (C ⊓ B)

theorem distributive_iff (A B C : Submodule K V) : DistributiveTriple A B C ↔ defect A B C = 0 := by
  rw [DistributiveTriple, ← defect_zero, ← defect_zero, ← defect_zero,
    ← defect_cycle A B C, defect_cycle C A B]
  simp

theorem power_nonneg (l : Limit) : 0 ≤ power l := by
  unfold power
  split <;> omega

theorem power_bound {l : Limit} (B C : Submodule K V) (h : Allowed l A T) :
    defect A B C - power l ≤ defect T B C := by
  have hu := (budget_window B C h.1).2.1
  unfold power
  split
  next hh =>
    have e := h.2 hh
    have hb : Budget A T (min (l.remove : ℤ) l.insert) (min (l.remove : ℤ) l.insert) := by
      have := h.1
      simp only [Budget, loss, inf_comm T A] at this ⊢
      omega
    have := (budget_window B C hb).2.1
    unfold defect at *
    omega
  next => unfold defect at *; omega

theorem lower_window (A B C : Submodule K V) {x y e : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : 0 ≤ e) (hu : e ≤ defect A B C) (hl : defect A B C - x - y ≤ e) :
    Window (frame B C) (profile B C A) x y e := by
  have := profile_fits B C A
  have : (frame B C).d = 0 := rfl
  simp only [Fits, Good, Below, defect, Window] at *
  omega

theorem reduce_one (A B C : Submodule K V) (l : Limit) {e : ℤ}
    (he : 0 ≤ e) (hu : e ≤ defect A B C) (hl : defect A B C - power l ≤ e) :
    ∃ T, Allowed l A T ∧ defect T B C = e := by
  unfold power at hl
  by_cases h : l.lock = true
  · rw [ite_eq_left h] at hl
    let x : ℤ := min (l.remove : ℤ) l.insert
    have hx : 0 ≤ x := by unfold x; omega
    have hw : RankedWindow (frame B C) (profile B C A) x x (rk A) e := by
      have := defect_caps A B C
      rw [RankedWindow, profile_size, frame_size]
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      apply lower_window A B C (by omega) (by omega) he hu
      unfold x
      omega
    obtain ⟨T, hb, hg, ht⟩ := (rank_and_defect A B C hx hx (rk A) e).mpr hw
    exact ⟨T, ⟨⟨hb.1.trans (min_le_left ..), hb.2.trans (min_le_right ..)⟩, fun _ => hg⟩, ht⟩
  · rw [ite_eq_right h] at hl
    obtain ⟨T, hb, ht⟩ := (defect_range A B C (x := l.remove) (y := l.insert)
      (by omega) (by omega) e).mpr (lower_window A B C (by omega) (by omega) he hu (by omega))
    exact ⟨T, ⟨hb, fun hh => (h hh).elim⟩, ht⟩

theorem repair_bound {D E F : Submodule K V} {l m n : Limit}
    (hl : Allowed l A D) (hm : Allowed m B E) (hn : Allowed n C F) :
    defect A B C - power l - power m - power n ≤ defect D E F := by
  have h1 := power_bound B C hl
  have h2 := power_bound C D hm
  have h3 := power_bound D E hn
  rw [defect_cycle D B C] at h1
  rw [defect_cycle E C D] at h2
  rw [defect_cycle F D E] at h3
  omega

theorem repair (A B C : Submodule K V) (l m n : Limit) {e : ℤ} (hu : e ≤ defect A B C) :
    (∃ D E F, Allowed l A D ∧ Allowed m B E ∧ Allowed n C F ∧ defect D E F = e) ↔
    0 ≤ e ∧ defect A B C - power l - power m - power n ≤ e := by
  constructor
  · rintro ⟨D, E, F, hl, hm, hn, rfl⟩
    exact ⟨defect_nonneg _ _ _, repair_bound hl hm hn⟩
  rintro ⟨he, hb⟩
  have := power_nonneg l
  have := power_nonneg m
  have := power_nonneg n
  obtain ⟨D, hd, h1⟩ := reduce_one A B C l (e := max e (defect A B C - power l))
    (by omega) (by omega) (by omega)
  rw [defect_cycle D B C] at h1
  obtain ⟨E, hh, h2⟩ := reduce_one B C D m (e := max e (defect B C D - power m))
    (by omega) (by omega) (by omega)
  rw [defect_cycle E C D] at h2
  obtain ⟨F, hf, h3⟩ := reduce_one C D E n he (by omega) (by omega)
  rw [defect_cycle F D E] at h3
  exact ⟨D,E,F,hd,hh,hf,h3⟩

theorem exact_repair (A B C : Submodule K V) (l m n : Limit) :
    (∃ D E F, Allowed l A D ∧ Allowed m B E ∧ Allowed n C F ∧ DistributiveTriple D E F) ↔
      defect A B C ≤ power l + power m + power n := by
  simp only [distributive_iff]
  rw [repair A B C l m n (defect_nonneg A B C)]
  omega

end Junction
