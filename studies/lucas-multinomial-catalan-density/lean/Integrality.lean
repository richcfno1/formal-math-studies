import Sparse

noncomputable section
namespace Cera
open Finset Filter Topology

def Admissible (U : Sequence) : Prop :=
  Valid U ∧ ∀ p, p.Prime → Appears U p → Ranked U p

def denominator (U : Sequence) (l m n : ℕ) :=
  fac U n ^ (l+1) * (U (n+1)).natAbs^l * fac U m

def unpaid (U : Sequence) (l m p n : ℕ) : Prop :=
  ∃ (_hp : p.Prime) (hr : Ranked U p), ¬credit hr.d (fac U l*l + fac U m) n

variable {P Q : ℤ} {U : Sequence} {n l p m : ℕ}

theorem Regular.admissible (h : Regular P Q U) : Admissible U := by
  obtain ⟨hl,_,_,hg,hu⟩ := h
  exact ⟨hu,fun _ hp ha => hl.ranked hg hp ha⟩

theorem Valid.unpaid_sparse (hu : Valid U) (l m p : ℕ) :
    sparse (unpaid U l m p) := by
  by_cases hp : p.Prime ∧ Ranked U p
  · apply (Tower.sparse _ (hp.2.tower hp.1 hu) (fac U l*l+fac U m)).mono
    rintro n ⟨_,_,h⟩
    exact h
  · apply sparse_empty
    rintro n ⟨h₁,h₂,_⟩
    exact hp ⟨h₁,h₂⟩

theorem Valid.den_pos (hu : Valid U) (l m n : ℕ) : 0 < denominator U l m n :=
  mul_pos (mul_pos (pow_pos (hu.fac_pos _) _) (pow_pos (hu.pos (Nat.succ_pos n)) _))
    (hu.fac_pos _)

theorem Valid.den_v (hu : Valid U) (l m n p : ℕ) :
    v p (denominator U l m n) =
      (l+1)*v p (fac U n)+l*v p (U (n+1)).natAbs+v p (fac U m) := by
  have hn := hu.fac_pos n
  have hk := hu.pos (Nat.succ_pos n)
  rw [denominator,v,Nat.factorization_mul (by positivity) (hu.fac_pos m).ne',
    Nat.factorization_mul (by positivity) (by positivity),Nat.factorization_pow,
    Nat.factorization_pow,add_apply,add_apply,smul_apply,
    smul_apply,smul_eq_mul,smul_eq_mul]
  rfl

theorem Valid.vanish (hu : Valid U) (hp : ¬Appears U p) (n : ℕ) :
    v p (fac U n) = 0 := by
  rw [hu.v_fac]
  exact sum_eq_zero fun i _ => Nat.factorization_eq_zero_of_not_dvd
    (fun h => hp ⟨i+1,by omega,h⟩)

theorem Admissible.cover (h : Admissible U) (hl : 0 < l)
    (he : ¬∃ p < fac U l+fac U m+1, unpaid U l m p n) :
    denominator U l m n ∣ fac U ((l+1)*n) := by
  have hu := h.1
  apply (Nat.factorization_le_iff_dvd (hu.den_pos _ _ _).ne' (hu.fac_pos _).ne').mp
  rw [Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · change v p (denominator _ _ _ _) ≤ v p _
    rw [hu.den_v]
    by_cases ha : Appears U p
    · have hr := h.2 p hp ha
      apply hr.valuation hp hu hl (hu.fac_pos _)
      intro h₀
      exact Classical.byContradiction fun hn => he ⟨p,by omega,hp,hr,hn⟩
    · have hz : v p (U (n+1)).natAbs = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hx => ha ⟨n+1,by omega,hx⟩
      rw [hu.vanish ha,hu.vanish ha,hz]
      simp
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

theorem Admissible.bad (h : Admissible U) (hl : 0 < l) (m : ℕ) :
    sparse (fun n => ¬(denominator U l m n ∣ fac U ((l+1)*n))) := by
  apply (sparse_bound (unpaid U l m) (h.1.unpaid_sparse l m) (fac U l+fac U m+1)).mono
  intro n hn
  exact Classical.byContradiction fun he => hn (h.cover hl he)

end Cera
