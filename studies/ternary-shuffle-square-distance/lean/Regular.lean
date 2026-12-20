import Faults
namespace Twins
open Finset
variable {u : ℕ → Bool} {r p i l : ℕ}

theorem Chain.bracket (c : Chain u r) (g : p<r) :
    ∃ l, l≤c.k ∧ c.A l < p+3 ∧ p+3 ≤ c.A (l+1) := by
  have ex : ∃ i, p+3 ≤ c.A i := ⟨c.k+1,by rw [c.last.1]; omega⟩
  have h := Nat.find_spec ex
  have d := Nat.find_min' ex (m:=c.k+1) (by rw [c.last.1]; omega)
  have f (m : ℕ) := Nat.find_min ex (m:=m)
  generalize Nat.find ex = j at h d f
  cases j with
  | zero => rw [c.start.1] at h; omega
  | succ j => exact ⟨j,by omega,lt_of_not_ge (f _ (Nat.lt_succ_self j)),h⟩

theorem Chain.hit (c : Chain u r) (h : 0<l) (g : l<c.k) (t : c.T (l+1)=c.T l+2)
    (a : c.A l < anchor p+3) (b : anchor p+3 ≤ c.A (l+1)) :
    c.x l = anchor p := by
  obtain ⟨j,e⟩ : ∃ j, l=j+1 := ⟨l-1,by omega⟩
  subst l
  have d := c.real (by omega : j<c.k)
  have f := c.real g
  have y := c.ym j (j+1) (by omega) g
  unfold Chain.S at d f
  by_contra q
  have eq : c.x (j+1) = c.x j + 2 ∧ c.x j + 1 = anchor p ∧ c.y (j+1) = c.y j := by omega
  have v := c.same (j+1) g
  rw [eq.1,eq.2.2,← c.same j (by omega)] at v
  exact anchor_jump eq.2.1 v

theorem Chain.regular (c : Chain u r) (g : anchor p < r) (d : anchor p+3 ∉ c.faults) :
    ∃ m, Regular c p m := by
  obtain ⟨l,h,a,b⟩ := c.bracket g
  have y := c.perfect h d (by omega) (by omega)
  have x := c.hit y.1 y.2.1 y.2.2.1 a b
  have s := c.perfect (by omega : l-1≤c.k) d
  rw [show l-1+1=l by omega] at s
  have t := c.progress (by omega : l-1≤c.k)
  rw [show l-1+1=l by omega] at t
  specialize s (by omega) (by omega)
  obtain ⟨m,e⟩ : ∃ m, l=m+2 := ⟨l-2,by omega⟩
  subst l
  rw [show m+2-1=m+1 by omega] at s
  rw [show m+2+1=m+3 by omega] at y b
  have z := c.perfect (by omega : m+3≤c.k) d (by omega)
  have q := c.progress (by omega : m+3≤c.k)
  specialize z (by omega)
  rw [show m+3+1=m+4 by omega] at z q
  have k := c.perfect (by omega : m+4≤c.k) d (by omega)
  have j := c.progress (by omega : m+4≤c.k)
  specialize k (by omega)
  refine ⟨m,k.2.1,x,?_⟩
  intro i i₀ i₁
  have t' : c.T (i+1+1) = c.T (i+1)+2 := by
    have : i=m ∨ i=m+1 ∨ i=m+2 ∨ i=m+3 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · exact s.2.2.1
    · exact y.2.2.1
    · exact z.2.2.1
    · exact k.2.2.1
  rw [(c.real (by omega : i+1<c.k)).2.2,(c.real (by omega : i<c.k)).2.2] at t'
  omega

end Twins
