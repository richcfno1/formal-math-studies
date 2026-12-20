import Small
namespace Minimum.Sheet
variable {R : Type} [DecidableEq R] [Fintype R] (S : Sheet R)

theorem missing {P Q W : R → Prop} (hc : 3 ≤ Fintype.card R)
    (tri : ∀ i : R, P i ∨ Q i ∨ W i) (uq : ∀ i j, Q i → Q j → i=j)
    (uw : ∀ i j, W i → W j → i=j) : ∃ i, P i := by
  by_contra hn
  have h (i : R) : Q i ∨ W i := (tri i).resolve_left (fun pi => hn ⟨i,pi⟩)
  have z : 0<(Finset.univ : Finset R).card := by rw [Finset.card_univ]; omega
  obtain ⟨i,_⟩ := Finset.card_pos.mp z
  obtain ⟨j,l,ij,il,jl⟩ := many_of_card hc i
  rcases h i with a|a <;> rcases h j with b|b <;> rcases h l with c|c <;>
    first | exact ij (uq i j a b) | exact il (uq i l a c) | exact jl (uq j l b c)
          | exact ij (uw i j a b) | exact il (uw i l a c) | exact jl (uw j l b c)

theorem three (hc : 3 ≤ Fintype.card R) :
    S.k*Fintype.card R ≤ (∑ i, S.y i) + S.tau + 1 := by
  have h := many_of_card hc
  let W (i : R) := S.y i=S.B ∧ ¬S.Flat i
  have tri (i : R) : S.Minor i ∨ W i ∨ S.Flat i := by
    by_cases f : S.Flat i
    · exact .inr (.inr f)
    have a := S.high i
    by_cases g : S.y i=S.B
    · exact .inr (.inl ⟨g,f⟩)
    · exact .inl ⟨f,by omega⟩
  have uq (i j : R) (a : W i) (b : W j) : i=j := by
    by_contra hn
    exact S.unique_y h hn (a.1.trans b.1.symm)
  have um (i j : R) := S.minor_unique (i:=i) (j:=j) h
  have uf (i j : R) := S.flat_unique (i:=i) (j:=j)
  obtain ⟨i,mi⟩ := missing hc tri uq uf
  obtain ⟨j,wj⟩ := missing (P:=W) hc (by intro r; have := tri r; tauto) um uf
  obtain ⟨l,fl⟩ := missing (P:=S.Flat) hc (by intro r; have := tri r; tauto) um uq
  have ij : i≠j := by intro e; exact (Nat.ne_of_lt mi.2) ((congrArg S.y e).trans wj.1)
  have il : i≠l := by intro e; subst l; exact mi.1 fl
  have jl : j≠l := by intro e; subst l; exact wj.2 fl
  have all : Finset.univ = ({i,j,l} : Finset R) := by
    symm
    apply Finset.eq_univ_of_forall
    intro r
    simp
    rcases tri r with a|a|a
    · exact .inl (um r i a mi)
    · exact .inr (.inl (uq r j a wj))
    · exact .inr (.inr (uf r l a fl))
  have card : Fintype.card R=3 := Finset.card_eq_three.mpr ⟨i,j,l,ij,il,jl,all⟩
  have e : S.tau ≠ S.B := by
    intro hn
    exact mi.1 (S.flat_max (S.last_strong hn ij (S.bp h i)))
  have := S.three_sum h ij il jl mi wj
  have := S.terminal
  have := S.gap
  rw [card,all,Finset.sum_insert (by simp [ij,il]),Finset.sum_insert (by simp [jl]),
    Finset.sum_singleton]
  omega

theorem deficit : S.k*Fintype.card R ≤ (∑ i, S.y i) + S.tau + 1 := by
  have f := S.gap
  have g := S.terminal
  by_cases h : 3 ≤ Fintype.card R
  · exact S.three h
  by_cases hc : Fintype.card R=2
  · obtain ⟨i,j,ne,e⟩ := (Finset.card_eq_two (s:=Finset.univ)).mp hc
    rw [hc,e,Finset.sum_insert (by simp [ne]),Finset.sum_singleton]
    have w := S.pair_sum ne
    by_cases a : S.tau=S.B
    · by_cases z : S.b i=0
      · have := (S.zero z).2.1
        have := S.yp j
        omega
      by_cases t : S.b j=0
      · have := (S.zero t).2.1
        have := S.yp i
        omega
      have u := S.flat_max (S.last_strong a ne (Nat.pos_of_ne_zero z))
      have v := S.flat_max (S.last_strong a ne.symm (Nat.pos_of_ne_zero t))
      exact (ne (S.flat_unique u v)).elim
    · omega
  by_cases hh : Fintype.card R=1
  · rw [hh,Nat.mul_one]; omega
  rw [show Fintype.card R=0 by omega,Nat.mul_zero]
  omega
end Minimum.Sheet
