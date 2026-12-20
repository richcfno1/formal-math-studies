import Leading

namespace Shevelev
noncomputable section
open Polynomial

theorem extend_mass {q n : ℕ} (k : ℕ) (h : q ∣ n) (l : q ∣ mass (F n)) :
    q ∣ mass (F (k*n)) := by
  have z := (pc n q).mpr h
  refine (expand_test q n k (by rw [z,zero_mul]) ?_).mpr ?_
  · intro w g _ hw hg
    rw [z,zero_dvd_iff] at hw hg
    simp [hw,hg]
  · rw [(test _ _).mp l,mul_zero]

theorem full_odd {p : ℕ} (hp : p.Prime) (ho : 2 < p) (n e : ℕ) :
    p^(e+1) ∣ mass (F n) ↔ p^(e+2) ∣ n := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h.trans (capF n)
    rw [hk,mul_comm] at h
    rw [hk,pow_succ p (e+1)]
    suffices p ∣ k from mul_dvd_mul dvd_rfl this
    by_contra t
    have c := (hp.coprime_iff_not_dvd.mpr t).pow_left (e+1)
    exact upper_pow hp ho e ((repeats _ _ k dvd_rfl c).mp h)
  · rintro ⟨k,rfl⟩
    rw [mul_comm]
    exact extend_mass k (pow_dvd_pow p (by omega)) (lower_pow hp _)

theorem full_two (n e : ℕ) : 2^e ∣ mass (F n) ↔ 2^e ∣ n := by
  refine ⟨fun h => h.trans (capF n),?_⟩
  rintro ⟨k,rfl⟩
  rw [mul_comm]
  exact extend_mass k dvd_rfl (pow_two e)

theorem even_mass (q m : ℕ) :
    q ∣ mass (E X m) ↔ q ∣ mass (F m) := by
  rw [mass_zero,test,E,map_S,map_add,map_natCast,redX,← C_eq_natCast,translate]

theorem capO (m : ℕ) : mass (O X m) ∣ 2*m+1 := by
  let u : ℤ[X] := 2*(X+(m:ℤ[X]))*F m+D X m
  let f := compRingHom (X-(m:ℤ[X]))
  have l : f (O X m) = u := by
    have v : f X = X-(m:ℤ[X]) := by simp [f]
    unfold O E u F
    rw [map_add,map_mul,map_mul,map_ofNat,map_add,map_mul,map_ofNat,map_natCast,
      map_S,map_D,map_add,map_natCast,v,sub_add_cancel]
    ring
  have d := map_dvd f ((mass_poly _ _).mp (dvd_refl (mass (O X m))))
  rw [l,map_natCast,← mass_poly,mass_iff] at d
  specialize d m
  unfold u at d
  rw [(topO m).2] at d
  exact_mod_cast d

theorem odd_mass (q m : ℕ) :
    q ∣ mass (O X m) ↔ q ∣ mass (F (2*m+1)) := by
  by_cases h : q ∣ 2*m+1
  · have z := (pc _ _).mpr h
    push_cast at z
    rw [mass_zero,test,← translate (m:ZMod q),C_eq_natCast,fold_odd X m z,
      ← C_eq_natCast, (monoD _ _).mul_right_eq_zero_iff]
    simp [O,E,map_D,map_S,map_ofNat]
  exact iff_of_false (fun t => h (t.trans (capO m))) (fun t => h (t.trans (capF _)))

def P (n : ℕ) : ℤ[X] := if n%2=0 then E X (n/2) else O X (n/2)

@[simp] theorem even_eq (m : ℕ) : P (2*m) = E X m := by simp [P]

@[simp] theorem odd_eq (m : ℕ) : P (2*m+1) = O X m := by
  rw [P,show (2*m+1)/2=m by omega,ite_eq_right (by omega)]

theorem exponent {p : ℕ} (hp : p.Prime) (n e : ℕ) :
    p^(e+1) ∣ mass (P n) ↔ p^(e+2) ∣ n := by
  have hp' := hp.two_le
  rcases Nat.even_or_odd' n with ⟨m,rfl|rfl⟩
  · rw [even_eq,even_mass]
    by_cases h : p=2
    · subst p
      rw [full_two,pow_succ' 2 (e+1),mul_dvd_mul_iff_left (by decide : (2:ℕ)≠0)]
    have h2 : ¬p ∣ 2 := fun d => h (le_antisymm (Nat.le_of_dvd (by decide) d) hp')
    have c := (hp.coprime_iff_not_dvd.mpr h2).pow_left (e+2)
    rw [full_odd hp (by omega)]
    exact ⟨fun d => dvd_mul_of_dvd_right d _,c.dvd_of_dvd_mul_left⟩
  · rw [odd_eq,odd_mass]
    by_cases h : p=2
    · subst p
      rw [full_two]
      exact iff_of_false (fun t => by have := (dvd_pow_self 2 (by omega)).trans t; omega)
        (fun t => by have := (dvd_pow_self 2 (by omega)).trans t; omega)
    exact full_odd hp (by omega) _ _

end
end Shevelev
