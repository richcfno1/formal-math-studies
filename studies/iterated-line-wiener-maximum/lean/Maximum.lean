import Relabel

namespace Ratio
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : Graph V} {x y : V}

def Clique (G : Graph V) : Prop := ∀ u v, u ≠ v → G.adj u v

omit [Fintype V] in
theorem Clique.iso (e : Clique G) : Iso G (complete V) (Equiv.refl V) :=
  fun u v => ⟨fun a => G.ne a,e u v⟩

theorem total_value (G : Graph V) (e : x ≠ y) (u v : V) :
    total G u v = total G x y * d (complete V) u v := by
  by_cases eq : u = v
  · subst v; simp [total,d_self]
  · rw [complete_dist eq,mul_one]
    exact total_constant G eq e

theorem total_mass (G : Graph V) (e : x ≠ y) :
    total G x y * mass (complete V) = Fintype.card (V ≃ V) * mass G := by
  calc
    _ = ∑ u, ∑ v, total G u v := by
      rw [mass_all,mul_sum]
      apply sum_congr rfl
      intro u _
      rw [mul_sum]
      exact sum_congr rfl (fun v _ => (total_value G e u v).symm)
    _ = ∑ p : V ≃ V, mass (copy G p) := by
      simp_rw [mass_all,total]
      rw [sum_comm (f:=fun p u => ∑ v, d (copy G p) u v)]
      exact sum_congr rfl (fun u _ => sum_comm)
    _ = _ := by
      have h (p : V ≃ V) : mass (copy G p) = mass G := (copy_iso G p).mass_eq
      simp [h]

theorem mass_pos (a : Full G) (s : Connected G) (e : x ≠ y) : 0 < mass G := by
  rw [mass_all]
  have f := (s x y (a x) (a y)).pos e
  exact f.trans_le ((single_le_sum (f:=d G x) (fun _ _ => Nat.zero_le _) (mem_univ y)).trans
    (single_le_sum (f:=fun u => ∑ v, d G u v) (fun _ _ => Nat.zero_le _) (mem_univ x)))

omit [Fintype V] in
theorem one_for_all (a : Full G) (s : Connected G) (e : x ≠ y) (p : V ≃ V) :
    1 ≤ d (copy G p) x y := (s.copy p x y (a _) (a _)).pos e

theorem mean_large (a : Full G) (s : Connected G) (e : x ≠ y) :
    Fintype.card (V ≃ V) ≤ total G x y := by
  have h := sum_le_sum (s:=univ) fun p _ => one_for_all a s e p
  simpa [total] using h

theorem mean_strict (a : Full G) (s : Connected G) (e : x ≠ y) (nc : ¬Clique G) :
    Fintype.card (V ≃ V) < total G x y := by
  unfold Clique at nc
  push Not at nc
  obtain ⟨u,v,uv,miss⟩ := nc
  rw [total_constant G e uv]
  have reach := s u v (a _) (a _)
  have lo := reach.pos uv
  have ne : d G u v ≠ 1 := by
    intro h
    have w := reach.shortest
    rw [h] at w
    cases w with
    | cons t q =>
      cases q
      exact miss t
  have fact : (∑ _p : V ≃ V, 1) < total G u v := by
    apply sum_lt_sum (fun p _ => one_for_all a s uv p)
    refine ⟨Equiv.refl V,mem_univ _,?_⟩
    rw [(copy_iso G _).metric,Equiv.refl_apply,Equiv.refl_apply]
    omega
  simpa using fact

theorem mean_bound (a : Full G) (s : Connected G) (e : x ≠ y) :
    Bound (copy G) (complete V) (total G x y) :=
  ⟨complete_connected V,s.copy,fun _ => Sub.top _,mean_large a s e,
    fun u v => (total_value G e u v).le⟩

theorem product_bound (k : ℕ) (a : Full G) (s : Connected G) (size : 3 ≤ Fintype.card V) :
    iterMass (k+1) G * mass (complete V) ≤ iterMass (k+1) (complete V) * mass G ∧
    (¬Clique G →
    iterMass (k+1) G * mass (complete V) < iterMass (k+1) (complete V) * mass G) := by
  obtain ⟨x,y,z,xy,xz,yz⟩ := Fintype.two_lt_card_iff.mp size
  have tri : Triangle (complete V) := ⟨x,y,z,xy,yz,xz.symm⟩
  have h := Bound.iterate k (mean_bound a s xy) tri
  have relabel (p : V ≃ V) : iterMass (k+1) (copy G p) = iterMass (k+1) G :=
    (copy_iso G p).iter _
  simp only [relabel,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at h
  let N := Fintype.card (V ≃ V)
  have np : 0 < N := Fintype.card_pos
  have pos := mass_pos (G:=complete V) (fun _ => trivial) (complete_connected V) xy
  have key : total G x y * iterMass (k+1) (complete V) * mass (complete V) =
      N * (iterMass (k+1) (complete V) * mass G) := by
    rw [mul_right_comm,total_mass G xy]
    unfold N
    ring
  constructor
  · apply le_of_mul_le_mul_left _ np
    rw [← key,← mul_assoc]
    exact Nat.mul_le_mul_right _ h.1
  · intro nc
    apply lt_of_mul_lt_mul_left _ np.le
    rw [← key,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (h.2 (mean_strict a s xy nc)) pos

theorem ratio_bound (k : ℕ) (a : Full G) (s : Connected G) (size : 3 ≤ Fintype.card V) :
    R (k+1) G ≤ R (k+1) (complete V) ∧
    (R (k+1) G = R (k+1) (complete V) ↔ Clique G) := by
  obtain ⟨x,y,_,xy,_⟩ := Fintype.two_lt_card_iff.mp size
  have p := mass_pos a s xy
  have q := mass_pos (G:=complete V) (fun _ => trivial) (complete_connected V) xy
  have pp : (0:ℚ) < W G := by unfold W; positivity
  have qq : (0:ℚ) < W (complete V) := by unfold W; positivity
  have h := product_bound k a s size
  constructor
  · unfold R
    rw [div_le_div_iff₀ pp qq]
    unfold W iterW
    have e : (iterMass (k+1) G : ℚ) * mass (complete V) ≤
        (iterMass (k+1) (complete V) : ℚ) * mass G := by exact_mod_cast h.1
    linarith
  · constructor
    · intro e
      by_contra miss
      unfold R at e
      rw [div_eq_div_iff pp.ne' qq.ne'] at e
      unfold W iterW at e
      have l : (iterMass (k+1) G : ℚ) * mass (complete V) <
          (iterMass (k+1) (complete V) : ℚ) * mass G := by exact_mod_cast h.2 miss
      linarith
    · intro full
      unfold R W iterW
      rw [full.iso.iter,full.iso.mass_eq]

theorem maximum_conjecture : Maximum := by
  intro k hk
  refine ⟨3,?_⟩
  intro V _ size G a s
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact (ratio_bound l a s size).1

end
end Ratio
