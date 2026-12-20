import Averaging

/-! Permutations lift to the edge labels at each step. We do not require
    transitivity of the action on any higher iterated graph. -/
namespace Ratio
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {G H : Graph V} {x y : V} {p : V ≃ V} {n : ℕ}

def Iso (G H : Graph V) (p : V ≃ V) : Prop :=
  ∀ x y, G.adj x y ↔ H.adj (p x) (p y)

theorem Iso.symm (a : Iso G H p) : Iso H G p.symm := by
  intro x y; simpa using (a (p.symm x) (p.symm y)).symm

theorem Iso.walk (a : Iso G H p) (w : Walk G x y n) : Walk H (p x) (p y) n := by
  induction w with
  | refl => exact .refl _
  | cons arc _ ih => exact .cons ((a _ _).mp arc) ih

theorem Iso.metric (a : Iso G H p) (x y : V) : d G x y = d H (p x) (p y) := by
  have l : Reach H (p x) (p y) → Reach G x y := by
    intro h
    simpa using (a.symm.walk h.shortest).reach
  by_cases h : Reach G x y
  · have lift := a.walk h.shortest
    have r := (a.symm.walk lift.reach.shortest).bound
    simpa using Nat.le_antisymm (show d G x y ≤ d H (p x) (p y) by simpa using r) lift.bound
  · have q : ¬ Reach H (p x) (p y) := fun e => h (l e)
    simp [d,h,q]

theorem Iso.edge (a : Iso G H p) {e : Finset V} (he : Edge G e) :
    Edge H (p.finsetCongr e) := by
  obtain ⟨u,v,uv,rfl⟩ := he
  exact ⟨p u,p v,(a _ _).mp uv,by simp⟩

theorem Iso.transfer (a : Iso G H p) {e f : Finset V} (ef : (line G).adj e f) :
    (line H).adj (p.finsetCongr e) (p.finsetCongr f) := by
  obtain ⟨l,r,ne,x,hx,hy⟩ := ef
  refine ⟨a.edge l,a.edge r,p.finsetCongr.injective.ne ne,p x,?_,?_⟩
  · simpa [Equiv.finsetCongr_apply,mem_map_equiv] using hx
  · simpa [Equiv.finsetCongr_apply,mem_map_equiv] using hy

theorem Iso.line (a : Iso G H p) : Iso (Ratio.line G) (Ratio.line H) p.finsetCongr := by
  intro e f
  refine ⟨a.transfer,fun t => ?_⟩
  have h := a.symm.transfer t
  rw [← Equiv.finsetCongr_symm] at h
  simpa only [Equiv.symm_apply_apply] using h

theorem Iso.mass_eq [Fintype V] (a : Iso G H p) : mass G = mass H := by
  rw [mass_all,mass_all]
  simp_rw [a.metric]
  calc
    _ = ∑ u, ∑ v, d H (p u) v :=
      sum_congr rfl (fun u _ => p.sum_comp (d H (p u)))
    _ = _ := p.sum_comp (fun u => ∑ v, d H u v)

theorem Iso.iter [Fintype V] (k : ℕ) (a : Iso G H p) :
    iterMass k G = iterMass k H := by
  induction k generalizing V with
  | zero => exact a.mass_eq
  | succ k ih => exact ih a.line

def copy (G : Graph V) (p : V ≃ V) : Graph V where
  active x := G.active (p x)
  adj x y := G.adj (p x) (p y)
  symm := fun e => G.symm e
  ne := fun e eq => G.ne e (congrArg p eq)
  live := fun e => G.live e

theorem copy_iso (G : Graph V) (p : V ≃ V) : Iso (copy G p) G p := fun _ _ => Iff.rfl

theorem Connected.copy (s : Connected G) (p : V ≃ V) : Connected (Ratio.copy G p) := by
  intro x y hx hy
  have w := (s (p x) (p y) hx hy).shortest
  simpa using ((copy_iso G p).symm.walk w).reach

theorem two_points {u v : V} (xy : x ≠ y) (uv : u ≠ v) :
    ∃ p : V ≃ V, p x = u ∧ p y = v := by
  let a := Equiv.swap x u
  have ax : a x = u := Equiv.swap_apply_left _ _
  have ay : u ≠ a y := by simpa [ax] using a.injective.ne xy
  refine ⟨a.trans (Equiv.swap (a y) v),?_,?_⟩
  · rw [Equiv.trans_apply,ax]
    exact Equiv.swap_apply_of_ne_of_ne ay uv
  · exact Equiv.swap_apply_left _ _

noncomputable instance permFinite [Fintype V] : Fintype (V ≃ V) :=
  Fintype.ofInjective (fun p : V ≃ V => (p : V → V))
    (fun _ _ h => Equiv.ext (congrFun h))

variable [Fintype V]
def total (G : Graph V) (x y : V) := ∑ p : V ≃ V, d (copy G p) x y

theorem total_constant {u v : V} (G : Graph V) (xy : x ≠ y) (uv : u ≠ v) :
    total G x y = total G u v := by
  obtain ⟨q,hx,hy⟩ := two_points uv xy
  let e := q.symm.equivCongr (Equiv.refl V)
  have ee (p : V ≃ V) (z : V) : e p z = p (q z) := rfl
  calc
    _ = ∑ p, d (copy G (e p)) u v := by
      apply sum_congr rfl
      intro p _
      rw [(copy_iso G p).metric,(copy_iso G (e p)).metric,ee,ee,hx,hy]
    _ = _ := e.sum_comp (fun p => d (copy G p) u v)

end
end Ratio
