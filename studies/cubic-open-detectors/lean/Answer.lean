import Routes

namespace Detect
namespace Lift

open Finset
open scoped Classical

def cover (z : Half × Half) := ({(false,z.1),(true,z.2)} : Finset V)ᶜ

noncomputable def optima : Finset (Finset V) := univ.filter (fun S => net.DET S ∧ S.card=54)

theorem opt_iff (S : Finset V) :
    net.DET S ∧ S.card=54 ↔ ∃ z, S=cover z := by
  have e := Graph.optimal_iff (S:=S) cubic linear bip diameter
  rw [size] at e
  constructor
  · rintro ⟨h,a⟩
    obtain ⟨⟨s,x⟩,⟨t,y⟩,ne,rfl⟩ := e.mp ⟨h,by omega⟩
    change s ≠ t at ne
    cases s <;> cases t
    · contradiction
    · exact ⟨(x,y),rfl⟩
    · exact ⟨(y,x),by simp [cover,pair_comm]⟩
    · contradiction
  · rintro ⟨⟨x,y⟩,rfl⟩
    obtain ⟨a,b⟩ := e.mpr ⟨(false,x),(true,y),Bool.false_ne_true,rfl⟩
    exact ⟨a,by omega⟩

theorem cover_injective : Function.Injective cover := by
  rintro ⟨x,y⟩ ⟨a,b⟩ eq
  have h := congrArg (fun S : Finset V => Sᶜ) eq
  simp only [cover,compl_compl] at h
  have e : (false,x) ∈ ({(false,a),(true,b)} : Finset V) := by rw [← h]; simp
  have f : (true,y) ∈ ({(false,a),(true,b)} : Finset V) := by rw [← h]; simp
  exact Prod.ext (by simpa using e) (by simpa using f)

theorem count : optima.card=784 := by
  have e : optima=univ.image cover := by
    ext S
    simp only [optima,mem_filter,mem_univ,true_and,opt_iff,mem_image]
    exact exists_congr fun _ => eq_comm
  rw [e,card_image_of_injective _ cover_injective,card_univ]
  simp [Half,Base,Level]

end Lift

open Finset

namespace Graph
variable {V : Type} [DecidableEq V] [Fintype V] (G : Graph V)
open scoped Classical

noncomputable def ball (x : V) (r : ℕ) := univ.filter (fun y => ∃ k ≤ r, G.Walk k x y)

omit [DecidableEq V] in
theorem stable {D r : ℕ} (d : G.DiameterLE D) (h : D ≤ r) (x : V) :
    G.ball x r = univ := by
  ext y
  obtain ⟨k,e,w⟩ := d x y
  exact iff_of_true (mem_filter.mpr ⟨mem_univ _,k,e.trans h,w⟩) (mem_univ _)

/-- On a finite nonempty graph test a rational density bound by clearing denominators. -/
def Meets (a b : ℕ) := ∃ S, G.DET S ∧ b*S.card ≤ a*Fintype.card V

end Graph

def Proposed (a b : ℕ) :=
  ∀ (V : Type) [DecidableEq V] [Fintype V] [Nonempty V] (G : Graph V),
    G.Cubic → G.Permits → G.Meets a b

open Lift

theorem fraction (a b : ℕ) : net.Meets a b ↔ 27*b ≤ 28*a := by
  constructor
  · rintro ⟨S,h,e⟩
    rw [size] at e
    have k := Nat.mul_le_mul_left b (minimum.2 S h)
    nlinarith
  · intro t
    obtain ⟨S,h,e⟩ := minimum.1
    exact ⟨S,h,by rw [e,size]; nlinarith⟩

theorem obstruction {a b : ℕ} (h : 28*a < 27*b) : ¬ Proposed a b := by
  intro bad
  exact (not_le.mpr h) ((fraction _ _).mp
    (bad V net cubic ((Graph.permitted cubic).mpr linear)))

theorem counterexample : ¬ Proposed 21 22 := obstruction (by decide)

theorem numbered : ¬ Proposed 20 21 := obstruction (by decide)

end Detect
