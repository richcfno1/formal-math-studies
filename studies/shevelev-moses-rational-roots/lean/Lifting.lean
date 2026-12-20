import Reduction

namespace Shevelev
noncomputable section
open Polynomial

theorem cancel_mass (p n q : ℕ) (h : 0 < p) :
    (p : ModP (p*q)) * S X X n = 0 ↔ q ∣ mass (F n) := by
  rw [← show red (p*q) ((p:ℤ[X])*F n) = (p:ModP (p*q))*S X X n by
        rw [map_mul,map_natCast,F,map_S,redX],
      ← mass_zero,mass_poly,mass_poly,Nat.cast_mul]
  exact mul_dvd_mul_iff_left (by exact_mod_cast h.ne' : (p:ℤ[X]) ≠ 0)

theorem mult_mass (a n q : ℕ) (hc : q.Coprime a) :
    (a : ModP q) * S X X n = 0 ↔ q ∣ mass (F n) := by
  rw [← show red q ((a:ℤ[X])*F n) = (a:ModP q)*S X X n by
        rw [map_mul,map_natCast,F,map_S,redX],
      ← mass_zero,mass_iff,mass_iff]
  simp only [coeff_natCast_mul,← Int.natAbs_dvd_natAbs,Int.natAbs_mul,
    Int.natAbs_natCast]
  exact forall_congr' fun _ => ⟨hc.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩

theorem expand_test (q n k : ℕ) (e : (n : ModP q)*n=0)
    (hw : ∀ w g, Step (X : ModP q) n w g → (n : ModP q) ∣ w → (n : ModP q) ∣ g →
      (k.choose 2:ModP q)*g=0 ∧ (k.choose 3:ModP q)*w*S X X n=0) :
    q ∣ mass (F (k*n)) ↔ (k:ModP q)*S X X n = 0 := by
  obtain ⟨w,g,h,d,f⟩ := steps X n e
  obtain ⟨i,j⟩ := hw w g h d f
  rw [test,← ((monoB n).pow 2).mul_right_eq_zero_iff,h.expansion,i,j,
    add_zero,add_zero,((monoB n).pow k).mul_right_eq_zero_iff,
    (monoB n).mul_right_eq_zero_iff]

theorem repeats (q n k : ℕ) (h : q ∣ n) (hc : q.Coprime k) :
    q ∣ mass (F (k*n)) ↔ q ∣ mass (F n) := by
  have e := (pc n q).mpr h
  refine (expand_test q n k (by rw [e,zero_mul]) ?_).trans (mult_mass k n q hc)
  intro w g _ hw hg
  rw [e,zero_dvd_iff] at hw hg
  simp [hw,hg]

theorem transfer {q n p : ℕ} (h : p ∣ mass (F n)) :
    (p : ModP q) ∣ S X X n := by
  have d := map_dvd (red q) ((mass_poly _ _).mp h)
  rwa [map_natCast,F,map_S,redX] at d

theorem lift_odd {p n : ℕ} (hp : p.Prime) (ho : 2<p) (hn : p ∣ n)
    (hs : 3<p ∨ p ∣ mass (F n)) :
    p*n ∣ mass (F (p*n)) ↔ n ∣ mass (F n) := by
  have z : (p:ModP (p*n))*n=0 := by rw [← Nat.cast_mul,pc]
  have e : (n:ModP (p*n))*n=0 := by
    rw [← Nat.cast_mul,pc]
    exact mul_dvd_mul hn dvd_rfl
  refine (expand_test (p*n) n p e ?_).trans (cancel_mass p n n hp.pos)
  rintro w g _ ⟨v,rfl⟩ ⟨u,rfl⟩
  obtain ⟨a,ha⟩ := hp.dvd_choose_self (k:=2) (by decide) ho
  constructor
  · rw [ha,Nat.cast_mul]
    linear_combination a*u*z
  rcases hs with t|t
  · obtain ⟨b,hb⟩ := hp.dvd_choose_self (k:=3) (by decide) t
    rw [hb,Nat.cast_mul]
    linear_combination b*v*S X X n*z
  · obtain ⟨b,hb⟩ := transfer (q:=p*n) t
    rw [hb]
    linear_combination (p.choose 3:ModP (p*n))*v*b*z

end
end Shevelev
