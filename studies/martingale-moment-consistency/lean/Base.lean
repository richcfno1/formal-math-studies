import Mathlib.LinearAlgebra.Pi
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
open Finset
namespace MomentPath

abbrev Law := (ℝ → ℝ) →ₗ[ℝ] ℝ
abbrev Kernel := ℝ → Law

def Covers (p : Law) (S : Finset ℝ) : Prop :=
  ∀ f g, (∀ x ∈ S, f x = g x) → p f = p g

structure Dist (p : Law) : Prop where
  mass : p (fun _ => 1) = 1
  pos : ∀ f, (∀ x, |x| ≤ 1 → 0 ≤ f x) → 0 ≤ p f
  finite : ∃ S : Finset ℝ, Covers p S

def point (x : ℝ) : Law where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def run (p : Law) (K : Kernel) : Law where
  toFun f := p (fun x => K x f)
  map_add' f g := by
    simp only [map_add]
    exact map_add p (fun x => K x f) (fun x => K x g)
  map_smul' c f := by
    simp only [map_smul, RingHom.id_apply]
    exact map_smul p c (fun x => K x f)

variable {p q : Law} {K : Kernel}

def Valid (K : Kernel) : Prop := ∀ x, |x| ≤ 1 → Dist (K x) ∧ K x id = x

def Link (p q : Law) : Prop := ∃ K, Valid K ∧ run p K = q

theorem point_dist {x : ℝ} (hx : |x| ≤ 1) : Dist (point x) :=
  ⟨rfl, fun _ hf => hf x hx, {x}, fun _ _ h => h x (mem_singleton_self _)⟩

theorem stay (p : Law) : Link p p := ⟨point, fun _ hx => ⟨point_dist hx,rfl⟩, rfl⟩

theorem Dist.mono (h : Dist p) {f g : ℝ → ℝ}
    (a : ∀ x, |x| ≤ 1 → f x ≤ g x) : p f ≤ p g := by
  have e := h.pos (g - f) (fun x hx => sub_nonneg.mpr (a x hx))
  rwa [map_sub, sub_nonneg] at e

theorem Dist.eq (h : Dist p) {f g : ℝ → ℝ}
    (a : ∀ x, |x| ≤ 1 → f x = g x) : p f = p g :=
  le_antisymm (h.mono fun x hx => (a x hx).le) (h.mono fun x hx => (a x hx).ge)

theorem scale (p : Law) (c : ℝ) (f : ℝ → ℝ) :
    p (fun x => c * f x) = c * p f := map_smul p c f

theorem plus (p : Law) (f g : ℝ → ℝ) :
    p (fun x => f x + g x) = p f + p g := map_add p f g

theorem minus (p : Law) (f g : ℝ → ℝ) :
    p (fun x => f x - g x) = p f - p g := map_sub p f g

theorem Dist.const (h : Dist p) (c : ℝ) : p (fun _ => c) = c := by
  simpa [h.mass] using scale p c (fun _ => 1)

theorem Dist.restrict (h : Dist p) :
    ∃ S : Finset ℝ, Covers p S ∧ ∀ x ∈ S, |x| ≤ 1 := by
  obtain ⟨S,hs⟩ := h.finite
  refine ⟨S.filter (fun x => |x| ≤ 1), fun f g e => ?_, fun _ hx => (mem_filter.mp hx).2⟩
  calc
    p f = p (fun x => if |x| ≤ 1 then g x else f x) := by
      apply hs
      intro x hx
      split
      · exact e x (mem_filter.mpr ⟨hx,by assumption⟩)
      rfl
    _ = p g := h.eq fun x hx => by simp [hx]

theorem run_eval (p : Law) (K : Kernel) (f : ℝ → ℝ) :
    run p K f = p (fun x => K x f) := rfl

theorem run_dist (hp : Dist p) (hk : Valid K) : Dist (run p K) := by
  constructor
  · rw [run_eval]
    exact (hp.eq (fun x hx => (hk x hx).1.mass)).trans hp.mass
  · intro f hf
    rw [run_eval]
    exact hp.pos _ fun x hx => (hk x hx).1.pos f hf
  obtain ⟨S,hs,hu⟩ := hp.restrict
  have e : ∀ x ∈ S, ∃ T, Covers (K x) T := fun x hx => (hk x (hu x hx)).1.finite
  choose! T ht using e
  refine ⟨S.biUnion T, fun f g d => ?_⟩
  rw [run_eval, run_eval]
  exact hs _ _ fun x hx => ht x hx _ _ fun y hy => d y (mem_biUnion.mpr ⟨x,hx,hy⟩)

theorem Link.dist (hp : Dist p) (h : Link p q) : Dist q := by
  obtain ⟨K,hK,rfl⟩ := h
  exact run_dist hp hK

theorem mean_preserved (hp : Dist p) (h : Link p q) : q id = p id := by
  obtain ⟨K,hK,rfl⟩ := h
  rw [run_eval]
  exact hp.eq fun x hx => (hK x hx).2

end MomentPath
