import Global

namespace Harmonic

open SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ}

omit [Fintype V] in
theorem two (h : G.Connected) {S : Finset V} (p : Total G S) : 2 ≤ S.card := by
  obtain ⟨x⟩ := h.nonempty
  obtain ⟨y,m,_⟩ := p x
  obtain ⟨z,n,a⟩ := p y
  exact Finset.one_lt_card.mpr ⟨y,m,z,n,a.ne⟩

theorem sizes (h : G.IsTree) (p : Minimum G t) : 2 ≤ t ∧ t ≤ Fintype.card V := by
  obtain ⟨S,q,rfl⟩ := p.1
  exact ⟨two h.connected q,S.card_le_univ⟩

theorem uniform (h : G.IsTree) (p : Minimum G t) :
    7*(t:ℚ)+10-24/(Fintype.card V:ℚ) ≤ 12*index G := by
  by_cases n : 3 ≤ Fintype.card V
  · exact improved h n p
  have ⟨u,v⟩ := sizes h p
  have a : Fintype.card V=2 := by omega
  have b : t=2 := by omega
  have d (x : V) : G.degree x=1 := by
    obtain ⟨S,f,_⟩ := p.1
    obtain ⟨y,_,e⟩ := f x
    have z := (G.degree_pos_iff_exists_adj x).mpr ⟨y,e⟩
    have z' := G.degree_lt_card_verts x
    omega
  have l (x : V) : (G.neighborFinset x).card=1 := by rw [G.card_neighborFinset_eq_degree,d]
  norm_num [index,d,l,a,b]

theorem identity (n t : ℕ) (e : t ≤ n) :
    proposed n t = 2 - 2/((n:ℚ)-t+1) - ((t:ℚ)-1)/(((n:ℚ)-t+1)*(n-t+2))+7*(t-1:ℚ)/12 := by
  have z : 0 ≤ (n:ℚ)-t := sub_nonneg.mpr (by exact_mod_cast e)
  unfold proposed
  field_simp
  ring

theorem compare (n t : ℕ) (d : 2 ≤ t) (e : t ≤ n) :
    12*(proposed n t - 7/12 + 3/(((n:ℚ)-1)*n)) ≤ 7*(t:ℚ)+10-24/n := by
  have z : 0 ≤ (n:ℚ)-t := sub_nonneg.mpr (by exact_mod_cast e)
  have a : 2 ≤ (t:ℚ) := by exact_mod_cast d
  have c : 0 < (n:ℚ)-1 := by linarith
  have k : 0 < (n:ℚ) := by linarith
  have u : 2/((n:ℚ)-1) ≤ 2/((n:ℚ)-t+1) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have v : 1/(((n:ℚ)-1)*n) ≤ ((t:ℚ)-1)/(((n:ℚ)-t+1)*(n-t+2)) := by
    apply div_le_div₀ (by linarith) (by linarith) (by positivity)
    exact mul_le_mul (by linarith) (by linarith) (by linarith) c.le
  have j : 2/((n:ℚ)-1) = 2/(n:ℚ)+2/(((n:ℚ)-1)*n) := by field_simp; ring
  rw [identity n t e]
  simp only [div_eq_mul_inv] at u v j ⊢
  linarith

theorem corrected (h : G.IsTree) (p : Minimum G t) :
    proposed (Fintype.card V) t - 7/12 + 3/(((Fintype.card V:ℚ)-1)*Fintype.card V) ≤ index G := by
  have ⟨a,b⟩ := sizes h p
  linarith [uniform h p, compare _ _ a b]

end Harmonic
