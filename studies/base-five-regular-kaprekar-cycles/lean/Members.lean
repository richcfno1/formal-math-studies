import Classification

noncomputable section
namespace Kaprekar
open Finset


variable {i j : Index} {x y n : ℕ}

/-- An actual integer with the prescribed index on a regular cycle. -/
def Member (i : Index) (x : ℕ) :=
  x < 5^i.size ∧ idx i.size x = i ∧ Loop (T i.size) (fun y => (idx i.size y).regular) x

def PrimitiveMember (i : Index) (x : ℕ) :=
  x < 5^i.size ∧ idx i.size x = i ∧ Loop (T i.size) (fun y => (idx i.size y).primitive) x

theorem F_size (i : Index) : (F i).size = i.size := idx_size _ _

theorem F_iter_size (i : Index) (k : ℕ) : (F^[k] i).size = i.size := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',F_size,ih]

theorem T_idx (n x : ℕ) (k : ℕ) :
    idx n ((T n)^[k] x) = F^[k] (idx n x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih,T,F,idx_size]

theorem delta_iter (i : Index) (k : ℕ) :
    (T i.size)^[k] i.delta = (F^[k] i).delta := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,T,F,F_iter_size]

theorem Reg.member (h : Reg i) : ∃ x, Member i x := by
  obtain ⟨j,hj,rfl⟩ := h.pred
  refine ⟨j.delta,?_⟩
  rw [Member,F_size]
  refine ⟨delta_bound _,rfl,?_,fun k => ?_⟩
  · obtain ⟨q,p,t⟩ := hj.1
    exact ⟨q,p,by rw [delta_iter,t]⟩
  simp only [T_idx]
  exact h.2 k

theorem Member.reg (h : Member i x) : Reg i := by
  obtain ⟨q,p,t⟩ := h.2.2.1
  refine ⟨⟨q,p,?_⟩,fun k => ?_⟩
  · exact (congrArg (F^[q]) h.2.1).symm.trans
      ((T_idx i.size x q).symm.trans (by rw [t,h.2.1]))
  have g := h.2.2.2 k
  simp only [T_idx,h.2.1] at g
  exact g

theorem Loop.unique {P : ℕ → Prop} (a : Loop (T n) P x) (b : Loop (T n) P y)
    (e : idx n x = idx n y) : x=y := by
  obtain ⟨q,p,t⟩ := a.1
  obtain ⟨r,t₁,t₂⟩ := b.1
  have h₁ : (T n)^[q*r] x = x := (show Function.IsPeriodicPt (T n) q x from t).mul_const r
  have h₂ : (T n)^[q*r] y = y := (show Function.IsPeriodicPt (T n) r y from t₂).const_mul q
  obtain ⟨k,z⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos p t₁).ne'
  rw [z,Function.iterate_succ_apply] at h₁ h₂
  have l : T n x = T n y := congrArg Index.delta e
  rw [l] at h₁
  exact h₁.symm.trans h₂

theorem Member.unique (h : Member i x) (g : Member i y) : x=y :=
  h.2.2.unique g.2.2 (h.2.1.trans g.2.1.symm)

theorem Member.period (h : Member i x) :
    Function.minimalPeriod (T i.size) x = Function.minimalPeriod F i := by
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro j
  have t := T_idx i.size x j
  rw [h.2.1] at t
  constructor
  · intro g
    rw [show (T i.size)^[j] x=x from g,h.2.1] at t
    exact t.symm
  intro g
  rw [show F^[j] i=i from g] at t
  exact (h.2.2.shift j).unique h.2.2 (t.trans h.2.1.symm)

theorem PrimitiveMember.member (h : PrimitiveMember i x) : Member i x :=
  ⟨h.1,h.2.1,h.2.2.1,fun j => (h.2.2.2 j).1⟩

theorem Member.lift (h : Member i x) (t : i.d0=1) : PrimitiveMember i x := by
  refine ⟨h.1,h.2.1,h.2.2.1,fun j => ⟨h.2.2.2 j,?_⟩⟩
  rw [T_idx,h.2.1]
  induction j with
  | zero => exact t
  | succ j ih =>
    rw [Function.iterate_succ_apply',stable (h.reg.shift _),ih]

end Kaprekar
