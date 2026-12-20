import Return

noncomputable section
namespace Kaprekar
open Finset


def content (u : Triple) := (u.a.gcd u.b).gcd u.c
variable {u : Triple} {r a b c n : ℕ} {t x y z : ZMod r}

theorem fixes_gcd (h : t*a = (a:ZMod r)) (g : t*b = (b:ZMod r)) :
    t * (a.gcd b:ℕ) = (a.gcd b:ℕ) := by
  have e := congrArg (Int.cast : ℤ → ZMod r) (Nat.gcd_eq_gcd_ab a b)
  simp only [Int.cast_natCast,Int.cast_add,Int.cast_mul] at e
  rw [e,mul_add,←mul_assoc,h,←mul_assoc,g]

theorem fixes_one (hc : content u=1) (h : t*u.a=(u.a:ZMod r))
    (g : t*(↑(u.a+u.b:ℕ))=↑(u.a+u.b:ℕ)) (k : t*u.c=(u.c:ZMod r)) : t=1 := by
  rw [Nat.cast_add,mul_add,h] at g
  have v := fixes_gcd (fixes_gcd h (add_left_cancel g)) k
  rw [← content,hc,Nat.cast_one,mul_one] at v
  exact v

theorem three_slots (h : [t*x,t*y,t*z].Perm [x,y,z]) :
    ∃ d : ℕ, (d=1 ∨ d=2 ∨ d=3) ∧ t^d*x=x ∧ t^d*y=y ∧ t^d*z=z := by
  rw [perm3] at h
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact ⟨1,by omega,by simpa only [pow_one] using And.intro a (And.intro b c)⟩
  · exact ⟨2,by omega,by simp only [pow_two,mul_assoc,a,b,c,and_self]⟩
  · exact ⟨2,by omega,by simp only [pow_two,mul_assoc,a,b,c,and_self]⟩
  · exact ⟨3,by omega,by simp only [pow_succ,pow_zero,one_mul,mul_assoc,a,b,c,and_self]⟩
  · exact ⟨3,by omega,by simp only [pow_succ,pow_zero,one_mul,mul_assoc,a,b,c,and_self]⟩
  exact ⟨2,by omega,by simp only [pow_two,mul_assoc,a,b,c,and_self]⟩

theorem stabilizer (h : content u=1) (e : (scale t (residues r u)).Perm (residues r u)) :
    ∃ d : ℕ, (d=1 ∨ d=2 ∨ d=3) ∧ t^d=1 := by
  simp only [scale,residues,parts,List.map_cons,List.map_nil] at e
  obtain ⟨d,j,a,b,c⟩ := three_slots e
  exact ⟨d,j,fixes_one h a b c⟩

theorem short (h : content u=1) (f : returns u n) :
    ∃ d : ℕ, (d=1 ∨ d=2 ∨ d=3) ∧ sign (mass u) (n*d) := by
  unfold returns at f
  rcases f with g|g
  · obtain ⟨d,p,t⟩ := stabilizer h g.symm
    exact ⟨d,p,Or.inl (by rw [pow_mul]; exact t)⟩
  have s : (scale (-(2^n)) (residues (mass u) u)).Perm (residues (mass u) u) := by
    simpa [scale,Function.comp_def] using g.symm
  obtain ⟨d,p,t⟩ := stabilizer h s
  refine ⟨d,p,?_⟩
  unfold sign
  rw [pow_mul]
  rcases p with rfl|rfl|rfl
  · exact Or.inr (by simpa using congrArg Neg.neg t)
  · exact Or.inl (by simpa using t)
  exact Or.inr (by simpa [show (3:ℕ)=2+1 by decide,pow_succ] using congrArg Neg.neg t)

theorem factor (h : Good u) (c : content u=1) :
    ∃ d : ℕ, (d=1 ∨ d=2 ∨ d=3) ∧ sigma (mass u) = Function.minimalPeriod move u * d := by
  have q := (bound h).1
  obtain ⟨d,p,e⟩ := short c ((exact_test h _).mp Function.iterate_minimalPeriod)
  obtain ⟨k,t⟩ := (bound h).2
  have z := sigma_dvd h.odd e
  rw [t,Nat.mul_dvd_mul_iff_left q] at z
  refine ⟨k,?_,t⟩
  rcases p with rfl|rfl|rfl
  · exact Or.inl (Nat.dvd_one.mp z)
  · have := (Nat.dvd_prime Nat.prime_two).mp z
    omega
  have := (Nat.dvd_prime Nat.prime_three).mp z
  omega

end Kaprekar
