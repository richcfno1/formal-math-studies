import Extrema
import Mathlib.Data.Fintype.EquivFin

/-! Literal unordered-pair sum and the singleton convention. -/
namespace Irregularity
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]
def unordered (G : Graph V) (label : V → ℕ) : ℤ :=
  ∑ x, ∑ y ∈ univ.filter (fun y => label x < label y), (d G x-d G y)^2

theorem unordered_twice (G : Graph V) (label : V → ℕ) (inj : Function.Injective label) :
    twiceSigma G = 2 * unordered G label := by
  let f (x y : V) := if label x < label y then (d G x-d G y)^2 else 0
  have split (x y : V) : (d G x-d G y)^2 = f x y + f y x := by
    unfold f
    rcases lt_trichotomy (label x) (label y) with h | h | h
    · simp [h,not_lt.mpr h.le]
    · rw [inj h]; simp
    · simp [h,not_lt.mpr h.le]; ring
  have u : unordered G label = ∑ x, ∑ y, f x y :=
    sum_congr rfl (fun _ _ => sum_filter _ _)
  rw [u,two_mul,twiceSigma]
  calc
    _ = ∑ x, ∑ y, (f x y + f y x) :=
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => split x y
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f:=fun x y => f y x)]

def sigma (G : Graph V) := unordered G (fun v => (Fintype.equivFin V v).val)

theorem double (G : Graph V) : twiceSigma G = 2*sigma G :=
  unordered_twice G _ (fun _ _ h => (Fintype.equivFin V).injective (Fin.ext h))

theorem literal (hn : 1 ≤ n V) :
    ∃ H : Graph V, Connected H ∧ Free H ∧ CompleteBipartite H ∧
      ∀ G : Graph V, Connected G → Free G →
        sigma G ≤ sigma H ∧ (sigma G = sigma H → CompleteBipartite G) := by
  by_cases t : 2 ≤ n V
  · obtain ⟨H,a,b,c,r⟩ := conjecture t
    refine ⟨H,a,b,c,?_⟩
    intro G h f
    obtain ⟨l,e⟩ := r G h f
    rw [double,double] at l e
    exact ⟨by omega,fun q => e (by rw [q])⟩
  have one : Fintype.card V ≤ 1 := by unfold n at *; omega
  have eq : ∀ a b : V, a=b := Fintype.card_le_one_iff.mp one
  let H : Graph V := ⟨fun _ _ => False,fun e => e,fun _ e => e⟩
  have c : Connected H := by
    rintro T ⟨x,hx⟩ ⟨y,hy⟩
    exact False.elim (hy ((eq x y) ▸ hx))
  have cb (G : Graph V) : CompleteBipartite G := by
    refine ⟨univ,∅,⟨⟨by simp,by simp⟩,?_,by simp⟩,by simp⟩
    intro x y _ _
    rw [eq x y]
    exact G.loop y
  have z (G : Graph V) : sigma G = 0 := by
    unfold sigma unordered
    exact sum_eq_zero fun x _ => sum_eq_zero fun y _ => by rw [eq x y]; simp
  exact ⟨H,c,fun e => False.elim e,cb H,fun G _ _ =>
    ⟨by rw [z,z],fun _ => cb G⟩⟩

theorem sharp_value {k a : ℤ} (s : Scope (n V) k) (b : Best (n V) k a) :
    ∃ H : Graph V, Maximizes H k ∧ (n V)^4 - 16*sigma H = loss (n V) k a := by
  obtain ⟨H,f,m⟩ := realize s b.1
  exact ⟨H,optimal s f m b,by linarith [m.value s,double H]⟩

end
end Irregularity
