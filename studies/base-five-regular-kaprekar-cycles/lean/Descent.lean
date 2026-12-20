import Loops

noncomputable section
namespace Kaprekar
open Finset


variable {u v : Triple} {k : ℕ} {i : Index}

def half (u : Triple) : Triple := ⟨u.a/2,u.b/2,u.c/2⟩
def doubled (u : Triple) := u.a%2=0 ∧ u.b%2=0 ∧ u.c%2=0

theorem Active.growth (h : Active u) :
    mass (move u)=mass u ∧ 2 ≤ (move u).a ∧ 2 ≤ (move u).b ∧ (move u).b%2=0 := by
  obtain ⟨a,b,c⟩ := u
  generalize e : move ⟨a,b,c⟩ = v
  unfold Active at h
  rw [e] at h
  obtain ⟨p,q,r,t⟩ := h
  simp only at p q r t
  rcases t with ⟨e0,e1,rfl⟩ | ⟨e0,e1,rfl⟩ | ⟨e0,e1,rfl⟩ | ⟨e0,e1,e2,rfl⟩ | ⟨e0,e1,rfl⟩ | ⟨e0,rfl⟩ <;>
    simp only [out,mass] <;> omega

theorem Circuit.basic (h : Circuit u) : 2 ≤ u.a ∧ 2 ≤ u.b ∧ u.b%2=0 := by
  obtain ⟨v,t,rfl⟩ := h.pred
  exact t.now.growth.2

theorem Circuit.conserved (h : Circuit u) (j : ℕ) : Kaprekar.mass (move^[j] u)=Kaprekar.mass u := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',(h.2 j).growth.1,ih]

theorem Active.parity (h : Active u) (p : u.b%2=0) :
    ((move u).a%2=0 ∨ (move u).c < (move u).a) ∧
    (mass u%2=0 → (move u).a%2=0) := by
  obtain ⟨a,b,c⟩ := u
  generalize e : move ⟨a,b,c⟩ = v
  unfold Active at h
  rw [e] at h
  obtain ⟨x,y,z,t⟩ := h
  simp only at p x y z t
  rcases t with ⟨e0,e1,rfl⟩ | ⟨e0,e1,rfl⟩ | ⟨e0,e1,rfl⟩ | ⟨e0,e1,e2,rfl⟩ | ⟨e0,e1,rfl⟩ | ⟨e0,rfl⟩ <;>
    simp only [out,mass] <;> omega

theorem Circuit.alternative (h : Circuit u) :
    (mass u%2=1 → Good u) ∧ (mass u%2=0 → doubled u) := by
  obtain ⟨x,y,z⟩ := h.basic
  have a := h.now.2.2.1
  obtain ⟨v,g,e⟩ := h.pred
  have q := g.now.parity (Circuit.basic g).2.2
  have r := g.now.growth.1
  rw [e] at q r
  unfold Good doubled mass at *
  omega

theorem Active.down (h : Active u) (p : doubled u) :
    Active (half u) ∧ half (move u) = move (half u) := by
  obtain ⟨a,b,c⟩ := u
  generalize e : move ⟨a,b,c⟩ = v
  unfold Active at h
  rw [e] at h
  obtain ⟨x,y,z,t⟩ := h
  simp only [doubled] at p
  simp only at x y z t
  have g : branch (a/2) (b/2) (c/2) (half v) := by
    rcases t with ⟨e0,e1,rfl⟩ | ⟨e0,e1,rfl⟩ | ⟨e0,e1,rfl⟩ | ⟨e0,e1,e2,rfl⟩ | ⟨e0,e1,rfl⟩ | ⟨e0,rfl⟩
    · unfold branch
      left
      simp only [out,half,Triple.mk.injEq]
      omega
    · unfold branch
      right; left
      simp only [out,half,Triple.mk.injEq]
      omega
    · unfold branch
      right; right; left
      simp only [out,half,Triple.mk.injEq]
      omega
    · unfold branch
      right; right; right; left
      simp only [out,half,Triple.mk.injEq]
      omega
    · unfold branch
      right; right; right; right; left
      simp only [out,half,Triple.mk.injEq]
      omega
    · unfold branch
      right; right; right; right; right
      simp only [out,half,Triple.mk.injEq]
      omega
  have t₁ : 0 < a/2 := by omega
  have t₂ : 0 < b/2 := by omega
  have t₃ : 0 < c/2 := by omega
  have b₁ := branch_eq g t₁ t₂
  exact ⟨⟨t₁,t₂,t₃,by rw [b₁] at g; exact g⟩,b₁⟩

theorem Circuit.down (h : Circuit u) (p : Kaprekar.mass u%2=0) : Circuit (half u) := by
  have t (j : ℕ) := (h.2 j).down ((Circuit.alternative (h.shift j)).2 (by rw [h.conserved]; exact p))
  have a (k : ℕ) : move^[k] (half u) = half (move^[k] u) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',(t k).2]
  obtain ⟨q,hq,e⟩ := h.1
  exact ⟨⟨q,hq,by rw [a,e]⟩,fun k => by rw [a]; exact (t k).1⟩

end Kaprekar
