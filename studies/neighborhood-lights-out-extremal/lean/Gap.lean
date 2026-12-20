import Pendant

namespace Lights

open SimpleGraph
open Family

variable {t : ℕ}

theorem at_end {n : ℕ} (h : 2 ≤ n) (e : Even n) :
    First n n.factorial (n/2-1) := by
  rw [Nat.even_iff] at e
  constructor
  · rw [show n-2*(n/2-1)-1=1 by omega]
    exact Nat.coprime_one_left _
  · intro j d b
    unfold Nat.Coprime at b
    rw [Nat.gcd_eq_left (Nat.dvd_factorial (by omega) (by omega))] at b
    omega

theorem even_factorial {n : ℕ} (h : 2 ≤ n) : Even n.factorial :=
  even_iff_two_dvd.mpr (Nat.dvd_factorial (by decide) h)

theorem large_factorial {n : ℕ} (h : 2 ≤ n) : 2 ≤ n.factorial :=
  (show 2 ≤ Nat.factorial 2 by decide).trans (Nat.factorial_le h)

theorem win (h : (13+2*t).Prime) : Winnable (dense t) (12+2*t).factorial := by
  let _ : NeZero (12+2*t).factorial := ⟨(Nat.factorial_pos _).ne'⟩
  exact criterion.mpr (h.coprime_factorial_of_lt (by omega))

theorem estimate (h : (13+2*t).Prime) :
    predicted (12+2*t) ((12+2*t)/2-1)+t=edges (dense t) ∧
    edges (dense t) ≤ maximum (12+2*t) (12+2*t).factorial ∧
    maximum (12+2*t) (12+2*t).factorial ≤ edges (dense t)+5 := by
  have w := win h
  have a := lower (order t) w
  have d := large_factorial (n:=12+2*t) (by omega)
  let _ : NeZero (12+2*t).factorial := ⟨by omega⟩
  let _ : Nontrivial (ZMod (12+2*t).factorial) := ZMod.nontrivial_iff.mpr (by omega)
  have b := ceiling (attained (order t) w)
  have s := size t
  have f : 11+2*t ≤ (12+2*t).choose 2 := by
    rw [Nat.choose_two_right,show 12+2*t-1=11+2*t by omega]
    have j := Nat.mul_le_mul_right (11+2*t) (show 2 ≤ 12+2*t by omega)
    omega
  unfold predicted
  exact ⟨by omega,a,by omega⟩

theorem no_supported {U : Type} [Fintype U] {G : SimpleGraph U}
    (c : Fintype.card U=12+2*t) (a : 0<t)
    (w : Winnable G (12+2*t).factorial) (r : edges (dense t) ≤ edges G) :
    ¬Supported Gᶜ := by
  intro s
  have l := supported_limit s (by rw [compl_compl,c]; exact w)
  have p := complement_edges G
  rw [c] at p
  have f := size t
  omega

theorem nonpendant {U : Type} [Fintype U] {G : SimpleGraph U}
    (c : Fintype.card U=12+2*t) (h : (13+2*t).Prime) (a : 0<t)
    (w : Extremal G (12+2*t).factorial) : ¬Pendant Gᶜ := by
  intro p
  have l : edges (dense t) ≤ edges G := by
    rw [w.2,c]
    exact (estimate h).2.1
  exact no_supported c a w.1 l (supports p)

theorem unbounded (d : ℕ) : ∃ (n l k : ℕ), 2 ≤ n ∧ 2 ≤ l ∧ Even n ∧ Even l ∧
    First n l k ∧ predicted n k+d < maximum n l ∧
    maximum n l ≤ predicted n k+(n/2-6)+5 := by
  obtain ⟨p,b,q⟩ := Nat.exists_infinite_primes (2*d+17)
  obtain ⟨u,e⟩ := q.odd_of_ne_two (by omega)
  let t := u-6
  have E : p=13+2*t := by omega
  rw [E] at q
  have r : Even (12+2*t) := Nat.even_iff.mpr (by omega)
  have a : 2 ≤ 12+2*t := by omega
  obtain ⟨i,j,v⟩ := estimate q
  exact ⟨_,_,_,a,large_factorial a,r,even_factorial a,at_end a r,by omega,by omega⟩

end Lights
