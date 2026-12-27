import Reweight
import Mathlib.Tactic.FinCases

noncomputable section
namespace Commons
open Finset
open scoped Classical

def weights : Bool → ℝ := fun j => if j then 1 else 2

def pool : Tech Bool :=
  { toFun := fun v _ => (v true + v false)/4
    map_add' := by intro v w; ext j; simp; ring
    map_smul' := by intro r v; ext j; simp; ring }

def blend : Tech Bool := pool + (1/4 : ℝ) • (LinearMap.id : Tech Bool)

def terms (i : Fin 3) : ℝ := (i.val+1 : ℝ)/4

theorem weights_pos : Positive weights := by
  intro j
  cases j <;> norm_num [weights]

theorem pool_interior : Interior pool := by
  constructor
  · intro j k
    cases k <;> norm_num [entry,pool,Pi.single_apply]
  · intro j
    norm_num [entry,pool,Pi.single_apply,Fintype.sum_bool]

theorem pool_singular : ¬Function.Injective pool := by
  let v : Bool → ℝ := fun t => if t then 1 else -1
  have he : pool v = pool 0 := by ext j; norm_num [pool,v]
  intro hi
  have h := congrFun (hi he) true
  norm_num [v] at h

theorem pool_cyclic : Cyclic pool weights := by
  intro W hw ha
  apply top_unique
  intro v _
  have e : v = (v false-v true) • weights +
      (4*(2*v true-v false)/3) • pool weights := by
    ext j
    cases j <;> simp [weights,pool] <;> ring
  rw [e]
  exact W.add_mem (W.smul_mem _ hw) (W.smul_mem _ (ha _ hw))

theorem blend_interior : Interior blend := by
  constructor
  · intro j k
    cases k <;> cases j <;> norm_num [entry,blend,pool,Pi.single_apply]
  · intro j
    cases j <;> norm_num [entry,blend,pool,Pi.single_apply,Fintype.sum_bool]

theorem blend_injective : Function.Injective blend := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v hv
  have ht := congrFun hv true
  have hf := congrFun hv false
  simp [blend,pool] at ht hf
  ext b
  cases b <;> simp <;> linarith

theorem blend_cyclic : Cyclic blend weights := by
  intro W hw ha
  apply pool_cyclic W hw
  intro v hv
  have e : pool v = blend v - (1/4 : ℝ) • v := by simp [blend]
  rw [e]
  exact W.sub_mem (ha _ hv) (W.smul_mem _ hv)

theorem flat_noncyclic : ¬ Cyclic pool (fun _ => 1) := by
  let f : (Bool → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj true : (Bool → ℝ) →ₗ[ℝ] ℝ) -
      (LinearMap.proj false : (Bool → ℝ) →ₗ[ℝ] ℝ)
  intro h
  have he := h (LinearMap.ker f) (by simp [f]) (fun v _ => by simp [f,pool])
  have ht : weights ∈ LinearMap.ker f := by rw [he]; trivial
  norm_num [weights,f] at ht

theorem terms_valid : Discounts terms := by
  intro i
  fin_cases i <;> norm_num [Patient,terms]

theorem terms_inj : Function.Injective terms := by
  intro i j h
  unfold terms at h
  apply Fin.ext
  exact_mod_cast (show (i.val : ℝ) = j.val by linarith)

theorem terms_rich : Fintype.card Bool < (support terms).card := by
  rw [support,card_image_of_injective _ terms_inj]
  simp

theorem singular_example (g : Bool → ℝ) :
    ∃ X, Nash pool g weights terms X ∧
      ¬ Identified pool g weights X terms {0} ∧
      Identified pool g weights X terms {0,1} ∧
      Calibrated pool g weights X terms {0} (sensor (fun b => if b then 1 else 0)) := by
  obtain ⟨X,hx,_⟩ := equilibrium_unique pool_interior weights_pos terms_valid g
  have hi := fun L => anchors_singular (L := L) pool_interior weights_pos terms_valid hx
    terms_rich pool_singular
  refine ⟨X,hx,?_,?_,?_⟩
  · simp [hi]
  · rw [hi,card_image_of_injective _ terms_inj]
    exact ⟨pool_cyclic,by decide⟩
  · have e := single_output pool_interior weights_pos terms_valid hx
      pool_cyclic terms_rich pool_singular 0 true
    have h : @Pi.single Bool (fun _ => ℝ) _ (fun a b => Classical.propDecidable (a=b))
        true 1 = (fun b => if b then 1 else 0) := by
      ext b
      cases b <;> simp
    rw [h] at e
    exact e

theorem invertible_example (g : Bool → ℝ) :
    ∃ X, Nash blend g weights terms X ∧ Identified blend g weights X terms {0} ∧
      ¬ Identified blend g weights X terms ∅ := by
  obtain ⟨X,hx,_⟩ := equilibrium_unique blend_interior weights_pos terms_valid g
  have hi := fun L => anchors_invertible (L := L) blend_interior weights_pos terms_valid hx
    terms_rich blend_injective
  exact ⟨X,hx,(hi _).mpr ⟨blend_cyclic,by simp⟩,by simp [hi]⟩

theorem noncyclic_example (g : Bool → ℝ) :
    ∃ X, Nash pool g (fun _ => 1) terms X ∧
      ¬ Identified pool g (fun _ => 1) X terms univ := by
  have hc : Positive (fun _ : Bool => 1) := fun _ => zero_lt_one
  obtain ⟨X,hx,_⟩ := equilibrium_unique pool_interior hc terms_valid g
  exact ⟨X,hx,fun h => flat_noncyclic (((identification pool_interior hc terms_valid hx).mp h).1)⟩

end Commons
