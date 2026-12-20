import Rigid

namespace Complementary

theorem digit_select (a b : ℕ) (ha : a%3 ≠ 0) (t : ℕ) (ht : t < 3) :
    ∃ r, r < 3 ∧ (a*r+b)%3=t := by
  by_cases e : b%3=t
  · exact ⟨0,by decide,by simpa⟩
  by_cases f : (a+b)%3=t
  · exact ⟨1,by decide,by simpa⟩
  refine ⟨2,by decide,?_⟩
  have h : b%3 < 3 := Nat.mod_lt _ (by decide)
  have g : a%3 < 3 := Nat.mod_lt _ (by decide)
  rw [Nat.add_mod] at f
  rw [Nat.add_mod,Nat.mul_mod]
  interval_cases a%3 <;> interval_cases b%3 <;> omega

theorem affine_rigidity {a b c d : ℕ} (ha : a%3 ≠ 0) (hc : c%3 ≠ 0)
    (eq : traceAt a b = traceAt c d) : a=c ∧ b=d := by
  by_cases same : a%3=c%3
  · exact rigid ha same eq
  obtain ⟨z,_,hz⟩ := digit_select a b ha 0 (by decide)
  have hd : (c*z+d)%3=0 := by
    by_contra hn
    obtain ⟨n,g⟩ := sample _ hn hc
    have h := congrFun eq (3*n+z)
    unfold traceAt at h
    rw [show c*(3*n+z)+d=c*(3*n)+(c*z+d) by ring,g] at h
    rw [show a*(3*n+z)+b=3*(a*n)+(a*z+b) by ring,zero_mod _ (by omega)] at h
    contradiction
  have sum (r : ℕ) : (a*r+b)%3+(c*r+d)%3=0 ∨ (a*r+b)%3+(c*r+d)%3=3 := by
    have h1 : (a+c)%3=0 := by omega
    have w (n : ℕ) : ((a+c)*n)%3=0 := by rw [Nat.mul_mod,h1]; simp
    have t := w z
    rw [Nat.add_mul] at t
    have tr := w r
    rw [Nat.add_mul] at tr
    omega
  obtain ⟨r,_,hr⟩ := digit_select a b ha 1 (by decide)
  obtain ⟨s,_,hs⟩ := digit_select a b ha 2 (by decide)
  have gr : (c*r+d)%3=2 := by have := sum r; omega
  have gs : (c*s+d)%3=1 := by have := sum s; omega
  have e1 : traceAt a ((a*r+b)/3) = traceAt (2*c) (2*((c*r+d)/3)+1) := by
    funext n
    have h := congrFun eq (3*n+r)
    unfold traceAt at h
    rw [next_one _ _ _ _ hr,next_two _ _ _ _ gr] at h
    exact Bool.not_inj h
  have e2 : traceAt (2*a) (2*((a*s+b)/3)+1) = traceAt c ((c*s+d)/3) := by
    funext n
    have h := congrFun eq (3*n+s)
    unfold traceAt at h
    rw [next_two _ _ _ _ hs,next_one _ _ _ _ gs] at h
    exact Bool.not_inj h
  have l := (rigid ha (by omega : a%3=(2*c)%3) e1).1
  have m := (rigid (by omega : (2*a)%3 ≠ 0) (by omega : (2*a)%3=c%3) e2).1
  omega

theorem no_tail_period {p N : ℕ} (hp : 0 < p) :
    ¬ ∀ n : ℕ, N ≤ n → bit (n+p) = bit n := by
  intro h
  have e : traceAt 1 (N+p) = traceAt 1 N := by
    funext n
    unfold traceAt
    rw [Nat.one_mul,← Nat.add_assoc,h _ (by omega)]
  have := (rigid (by decide : 1%3 ≠ 0) rfl e).2
  omega

end Complementary
