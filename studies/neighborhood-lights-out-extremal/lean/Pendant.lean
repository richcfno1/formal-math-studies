import Extremal

namespace Lights

open SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {l : ℕ}

def Supported (G : SimpleGraph V) :=
  ∀ v, G.degree v=1 ∨ ∃ u, ∀ w, G.Adj u w ↔ w=v

theorem supports (p : Pendant G) : Supported G := by
  obtain ⟨U,B,f,a⟩ := p
  have t (i : U) (w : V) : G.Adj (f (i,true)) w ↔ w=f (i,false) := by
    obtain ⟨⟨j,b⟩,rfl⟩ := f.surjective w
    cases b <;> simp [a,eq_comm]
  intro v
  obtain ⟨⟨i,b⟩,rfl⟩ := f.surjective v
  cases b
  · exact Or.inr ⟨_,t i⟩
  · exact Or.inl (degree_eq_one_iff_existsUnique_adj.mpr
      ⟨_,(t i _).mpr rfl,fun w e => (t i w).mp e⟩)

theorem supported_size (b : Supported G) : Fintype.card V ≤ 2*edges G := by
  have d (v : V) : 1 ≤ G.degree v := by
    rcases b v with a|⟨u,c⟩
    · exact a.ge
    · exact (degree_pos_iff_exists_adj _ _).mpr ⟨u,((c v).mpr rfl).symm⟩
  simpa [sum_degree] using Finset.sum_le_sum (s:=Finset.univ) (fun v _ => d v)

theorem column (G : SimpleGraph V) (x : State V l) (v : V) :
    around G x v=∑ u, if G.Adj v u then x u else 0 := by
  rw [around,← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext
  simp

theorem total (G : SimpleGraph V) (x : State V l) :
    ∑ v, around G x v=∑ u, (G.degree u:ZMod l)*x u := by
  simp only [column]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  have a : Finset.univ.filter (fun v => G.Adj v u)=G.neighborFinset u := by
    ext v
    simp [adj_comm]
  rw [← Finset.sum_filter,a,Finset.sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul]

theorem weight_step {x : State V l} {s : ZMod l}
    (b : Supported G) (h : ∀ v, around G x v=s) (v : V) :
    (G.degree v : ZMod l)*x v+s=x v+(G.degree v : ZMod l)*s := by
  rcases b v with a|⟨u,c⟩
  · simp [a]
  · have t : G.neighborFinset u={v} := by ext w; simp [c]
    have f := h u
    rw [around,t,Finset.sum_singleton] at f
    rw [f,add_comm]

theorem balance {x : State V l} {s : ZMod l}
    (b : Supported G) (h : ∀ v, around G x v=s) :
    (∑ u, x u)+(2*(edges G:ZMod l))*s=2*(Fintype.card V:ZMod l)*s := by
  have f := Finset.sum_congr (s₁:=Finset.univ) rfl (fun v _ => weight_step b h v)
  rw [Finset.sum_add_distrib,← total,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Nat.cast_sum,sum_degree] at f
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at f
  linear_combination -f

theorem forced [NeZero l] (b : Supported G) (w : Winnable Gᶜ l)
    (e : edges G < Fintype.card V) : (2*Fintype.card V-2*edges G-1).Coprime l := by
  obtain ⟨x,a⟩ := transfers w
  have q := balance b a
  rw [← ZMod.isUnit_iff_coprime]
  apply IsUnit.of_mul_eq_one ((∑ v,x v)-1)
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  linear_combination -q

theorem supported_limit (b : Supported G)
    (w : Winnable Gᶜ (Fintype.card V).factorial) : Fintype.card V ≤ edges G+1 := by
  by_contra! e
  let _ : NeZero (Fintype.card V).factorial := ⟨(Nat.factorial_pos _).ne'⟩
  have c := forced b w (by omega)
  have t := supported_size b
  unfold Nat.Coprime at c
  rw [Nat.gcd_eq_left (Nat.dvd_factorial (by omega) (by omega))] at c
  omega

end Lights
