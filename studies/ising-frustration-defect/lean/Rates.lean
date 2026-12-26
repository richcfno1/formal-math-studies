import Sharpness
open Filter Topology

open Finset
open scoped Classical
noncomputable section
namespace Frustration
variable {E G : Type*} [AddGroup G]
variable {c : E → Spin G} {a : Spin G} {S B D : Finset E} {t u : E → ℝ} {e : ℝ}

variable {X : Type*} {l : Filter X} {T U : X → E → ℝ}

theorem factor_limit (S : Finset E) (ht : ∀ i ∈ S, Tendsto (fun x => T x i) l (𝓝 0)) :
    Tendsto (fun x => floorFactor (T x) S) l (𝓝 1) ∧
    Tendsto (fun x => roofFactor (T x) S) l (𝓝 1) := by
  have hl (i) (hi : i ∈ S) := (tendsto_const_nhds (x := (1 : ℝ))).sub ((ht i hi).pow 2)
  have hu (i) (hi : i ∈ S) := (tendsto_const_nhds (x := (1 : ℝ))).add ((ht i hi).pow 2)
  exact ⟨by simpa [floorFactor] using tendsto_finsetProd S hl,
    by simpa [roofFactor] using tendsto_finsetProd S hu⟩

variable [Fintype G]

theorem part_limit (c : E → Spin G) (S : Finset E)
    (ht : ∀ i ∈ S, Tendsto (fun x => T x i) l (𝓝 0)) :
    Tendsto (fun x => part c (T x) S) l (𝓝 1) := by
  have hw (y : G) : Tendsto (fun x => weight c (T x) S y) l (𝓝 1) := by
    have h (i) (hi : i ∈ S) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add ((ht i hi).mul_const (c i y))
    simpa [weight] using tendsto_finsetProd S h
  have hh := (tendsto_finsetSum (univ : Finset G) (fun y _ => hw y)).div_const
    (Fintype.card G : ℝ)
  rw [← avg_const (G := G) 1]
  exact hh

theorem cycle_limit (c : E → Spin G) (S : Finset E)
    (ht : ∀ i ∈ S, Tendsto (fun x => T x i) l (𝓝 0)) :
    Tendsto (fun x => cycles c (T x) S) l (𝓝 1) := by
  have hd : ∀ i ∈ S, Tendsto (fun x => 2 * T x i) l (𝓝 0) :=
    fun i hi => by simpa using (ht i hi).const_mul 2
  simpa only [part_series, cycles, doubleWeight] using
    part_limit c S (T := fun x i => 2 * T x i) hd

theorem transfer (c : E → Spin G) (a : Spin G) (he : |e| ≤ 1)
    (ht : ∀ i ∈ S, Tendsto (fun x => T x i) l (𝓝 0))
    (hu : ∀ i ∈ S, Tendsto (fun x => U x i) l (𝓝 0))
    (hw : ∀ᶠ x in l, Window S (T x) (U x)) {z : X → ℝ} {L : ℝ}
    (hz : ∀ᶠ x in l, 0 ≤ z x)
    (hp : Tendsto (fun x => price c a S (T x) (U x) e / z x) l (𝓝 L)) :
    Tendsto (fun x => gap c a S (T x) (U x) e / z x) l (𝓝 L) := by
  have hd := (part_limit c S ht).mul (part_limit c S hu)
  obtain ⟨hf, hr⟩ := factor_limit S ht
  have hl := (hp.mul hf).div hd (by norm_num)
  have hh := ((hp.mul (cycle_limit c S ht)).mul hr).div hd (by norm_num)
  simp only [mul_one, div_one] at hl hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh
  · filter_upwards [hw, hz] with x hx hx'
    have h := div_le_div_of_nonneg_right (gap_sandwich c a hx he).1 hx'
    simpa only [Pi.div_apply, div_mul_eq_mul_div, div_right_comm (c := z x)] using h
  · filter_upwards [hw, hz] with x hx hx'
    have h := div_le_div_of_nonneg_right (gap_sandwich c a hx he).2 hx'
    simpa only [Pi.div_apply, div_mul_eq_mul_div, div_right_comm (c := z x)] using h

end Frustration
