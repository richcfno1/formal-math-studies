import Witness

namespace Lights
namespace Family

variable {t l : ℕ}

theorem values {x : State (V t) l} {s : ZMod l}
    (h : ∀ v, around (missing t) x v=s) :
    (∀ i, x (.inl i)=Core.weight s i) ∧ (∀ j, x (.inr j)=s) := by
  have a (i : Core.I) := (core x i).symm.trans (h _)
  have b : (fun i => x (.inl i))=Core.weight s := Core.identify a
  refine ⟨congrFun b,?_⟩
  rintro ⟨i,c⟩
  simpa using (leaf x i (!c)).symm.trans (h _)

theorem sum_constant {x : State (V t) l} {s : ZMod l}
    (h : ∀ v, around (missing t) x v=s) :
    (∑ v, x v)=((14+2*t:ℕ):ZMod l)*s := by
  obtain ⟨a,b⟩ := values h
  rw [Fintype.sum_sum_type]
  simp only [a,b,Core.sum_weight,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]
  push_cast
  ring

theorem zero {x : State (V t) l} (h : ∀ v, around (missing t) x v=0) :
    x=0 := by
  obtain ⟨a,b⟩ := values h
  funext v
  rcases v with i|j
  · exact (a i).trans (congrFun Core.zero i)
  · exact b j

theorem criterion [NeZero l] : Winnable (dense t) l ↔ (13+2*t).Coprime l := by
  rw [← ZMod.isUnit_iff_coprime]
  constructor
  · intro w
    obtain ⟨x,h⟩ := transfers (G:=missing t) w
    have a := sum_constant h
    apply IsUnit.of_mul_eq_one ((∑ v,x v)-1)
    push_cast at a ⊢
    linear_combination -a
  · intro e
    apply win_of_kernel
    intro x h
    have b : ∀ v, around (missing t) x v=∑ u,x u := by
      intro v
      simpa using constant (G:=missing t) (x:=x) (c:=0) h v
    have d := sum_constant b
    have f : (∑ u,x u)=0 := by
      apply e.mul_right_inj.mp
      push_cast at d ⊢
      linear_combination -d
    exact zero (fun v => (b v).trans f)

end Family
end Lights
