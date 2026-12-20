import Bounds
import Mathlib.Tactic.IntervalCases
namespace Boubaker
noncomputable section

variable {a : ℕ → ℤ} {k l : ℕ}

theorem repeats.sub (p : repeats a k) (q : repeats a l) (e : l≤k) :
    repeats a (k-l) := by
  intro n
  rw [←q (n+(k-l)),add_assoc,Nat.sub_add_cancel e,p n]

theorem repeats.multiple (p : repeats a k) (m : ℕ) : repeats a (k*m) := by
  induction m with
  | zero => intro n;simp
  | succ m ih =>
    intro n
    rw [Nat.mul_succ,←add_assoc,p,ih]

theorem repeats.modulo (p : repeats a k) (q : repeats a l) : repeats a (k%l) := by
  rw [Nat.mod_eq_sub_div_mul,mul_comm (k/l)]
  exact p.sub (q.multiple (k/l)) (Nat.mul_div_le _ _)

theorem repeats.bound (p : repeats a k) (hk : 0<k) : bounded a := by
  obtain ⟨m,_,u⟩ := Finset.exists_max_image (Finset.range k) (fun j => |a j|)
    ⟨0,Finset.mem_range.mpr hk⟩
  refine ⟨(a m).natAbs,?_⟩
  intro n
  have r := p.multiple (n/k) (n%k)
  rw [Nat.mod_add_div] at r
  rw [r,Int.natCast_natAbs]
  exact u _ (Finset.mem_range.mpr (Nat.mod_lt _ hk))

variable {r s : ℤ}

theorem anti (e : r^2=1) (s : ℤ) (n : ℕ) : h r s (n+6) = -h r s n := by
  have a := recurrence r s n
  have b := recurrence r s (n+2)
  rw [e] at a b
  linarith

theorem twelve (e : r^2=1) (s : ℤ) : repeats (h r s) 12 := by
  intro n
  rw [show n+12=n+6+6 by omega,anti e,anti e,neg_neg]

theorem smallest (e : r^2=1) (p : repeats (h r s) k) : 12 ∣ k := by
  have bad6 : ¬repeats (h r s) 6 := by
    intro u
    have t := u 0
    rw [anti e,(init r s).1] at t
    norm_num at t
  have bad4 : ¬repeats (h r s) 4 := by
    intro u
    have t := recurrence r s 1
    rw [e,u 1,(init r s).2.1,(init r s).2.2.2,e] at t
    norm_num at t
    have a := recurrence r s 0
    rw [e,u 0,(init r s).1,(init r s).2.2.1,e] at a
    linarith
  have twelve' := twelve e s
  have v := p.modulo twelve'
  suffices aux : ∀ j, j≤5 → repeats (h r s) j → j=0 by
    rw [Nat.dvd_iff_mod_eq_zero]
    have h := Nat.mod_lt k (by decide : 0<12)
    by_cases t : k%12 ≤ 5
    · exact aux _ t v
    by_cases g : k%12=6
    · rw [g] at v; exact (bad6 v).elim
    have := aux _ (by omega : 12-k%12 ≤ 5) (twelve'.sub v h.le)
    omega
  intro j l q
  interval_cases j
  · rfl
  · exact (bad6 (q.multiple 6)).elim
  · exact (bad6 (q.multiple 3)).elim
  · exact (bad6 (q.multiple 2)).elim
  · exact (bad4 q).elim
  · exact (bad6 ((twelve'.sub (q.multiple 2) (by decide)).multiple 3)).elim

theorem constant (n : ℕ) : h 0 1 n=1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have u := init 0 1
    match n with
    | 0 => exact u.1
    | 1 => norm_num [u.2.1]
    | 2 => norm_num [u.2.2.1]
    | 3 => norm_num [u.2.2.2]
    | j+4 =>
      have p := recurrence 0 1 j
      rw [ih j (by omega),ih (j+2) (by omega)] at p
      linarith

theorem classification : bounded (h r s) ↔ (r=0 ∧ s=1) ∨ r^2=1 := by
  constructor
  · intro u
    by_cases t : 4<r^2
    · obtain ⟨m,w⟩ := u
      have a := grows r s t m 0 (fun n _ => w n) 0 le_rfl
      rw [(init r s).1] at a
      contradiction
    have v : -2≤r ∧ r≤2 := by constructor <;> nlinarith
    have u₀ := recurrence r s 0
    have u₁ := recurrence r s 1
    obtain ⟨v₁,v₂⟩ := v
    interval_cases r
    all_goals try exact Or.inr (by decide)
    all_goals
      have f := noDrift _ _ (by norm_num) u
      rw [f 0,(init _ s).1,(init _ s).2.2.1] at u₀
      rw [f 1,(init _ s).2.1,(init _ s).2.2.2] at u₁
      norm_num at *
      omega
  rintro (⟨rfl,rfl⟩|e)
  · exact ⟨1,by simp [constant]⟩
  exact (twelve e s).bound (by decide)

end
end Boubaker
