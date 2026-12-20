import Indices

namespace Complementary

def traceAt (a b : ℕ) : ℕ → Bool := fun n => bit (a*n+b)

variable {a b c d : ℕ}

theorem hit_mod (x : ℕ) (h : x%9=1 ∨ x%9=5) : bit x = true := by
  rcases h with h|h
  · rw [show x=9*(x/9)+1 by omega]
    exact (hits _).1
  rw [show x=9*(x/9)+5 by omega]
  exact (hits _).2

theorem zero_mod (x : ℕ) (h : x%3=0) : bit x = false := by
  rw [show x=3*(x/3) by omega,zero]

theorem sample (x : ℕ) (h : x%3 ≠ 0) (ha : a%3 ≠ 0) :
    ∃ n, bit (a*(3*n)+x) = true := by
  have g : (x%9=1 ∨ x%9=5) ∨ ((3*a+x)%9=1 ∨ (3*a+x)%9=5) ∨
      ((6*a+x)%9=1 ∨ (6*a+x)%9=5) := by
    have u := Nat.mod_add_div a 3
    have v := Nat.mod_add_div x 9
    have w : x%9 < 9 := Nat.mod_lt _ (by decide)
    have z : a%3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases a%3 <;> interval_cases x%9 <;> omega
  rcases g with g|g|g
  · exact ⟨0,hit_mod _ (by simpa)⟩
  · exact ⟨1,hit_mod _ (by simpa [Nat.mul_comm] using g)⟩
  exact ⟨2,hit_mod _ (by rw [show a*(3*2)=6*a by omega]; exact g)⟩

theorem same_residue (ha : a%3 ≠ 0) (hc : a%3=c%3)
    (eq : traceAt a b = traceAt c d) : b%3=d%3 := by
  obtain ⟨r,hr⟩ : ∃ r, (a*r+b)%3=0 := by
    by_cases h0 : b%3=0
    · exact ⟨0,by simpa⟩
    by_cases h1 : (a+b)%3=0
    · exact ⟨1,by simpa⟩
    exact ⟨2,by rcases (show a%3=1 ∨ a%3=2 by omega) with h|h <;> rcases (show b%3=1 ∨ b%3=2 by omega) with g|g <;> omega⟩
  have ze : (c*r+d)%3=0 := by
    by_contra hn
    obtain ⟨n,g⟩ := sample _ hn (show c%3 ≠ 0 by omega)
    have h := congrFun eq (3*n+r)
    unfold traceAt at h
    rw [show c*(3*n+r)+d=c*(3*n)+(c*r+d) by ring,g] at h
    rw [show a*(3*n+r)+b=3*(a*n)+(a*r+b) by ring,zero_mod _ (by omega)] at h
    contradiction
  have he : a*r+b ≡ c*r+d [MOD 3] := hr.trans ze.symm
  exact (Nat.ModEq.mul_right r (show a ≡ c [MOD 3] from hc)).add_left_cancel he

theorem next_one (a b r n : ℕ) (h : (a*r+b)%3=1) :
    bit (a*(3*n+r)+b) = !bit (a*n+(a*r+b)/3) := by
  rw [show a*(3*n+r)+b=3*(a*n+(a*r+b)/3)+1 by
    rw [show a*(3*n+r)+b=3*(a*n)+(a*r+b) by ring]; omega,one]

theorem next_two (a b r n : ℕ) (h : (a*r+b)%3=2) :
    bit (a*(3*n+r)+b) = !bit (2*a*n+(2*((a*r+b)/3)+1)) := by
  rw [show a*(3*n+r)+b=3*(a*n+(a*r+b)/3)+2 by
    rw [show a*(3*n+r)+b=3*(a*n)+(a*r+b) by ring]; omega,two]
  congr 2
  ring

theorem lift_digit (k x y : ℕ) (h : x/3 ≡ y/3 [MOD 3^k]) (e : x%3=y%3) :
    x ≡ y [MOD 3^(k+1)] := by
  have t := (Nat.ModEq.refl (x%3)).add (h.mul_left' 3)
  rw [Nat.mod_add_div,e,Nat.mod_add_div,← pow_succ'] at t
  exact t

theorem congruences (k : ℕ) {a b c d : ℕ} (ha : a%3 ≠ 0) (hc : a%3=c%3)
    (eq : traceAt a b = traceAt c d) :
    a ≡ c [MOD 3^k] ∧ b ≡ d [MOD 3^k] := by
  induction k generalizing a b c d with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ k ih =>
    have hb := same_residue ha hc eq
    have child (r : ℕ) (hr : (a*r+b)%3 ≠ 0) :
        a*r+b ≡ c*r+d [MOD 3^(k+1)] := by
      have e : (a*r+b)%3=(c*r+d)%3 :=
        ((Nat.ModEq.mul_right r (show a ≡ c [MOD 3] from hc)).add
          (show b ≡ d [MOD 3] from hb))
      apply lift_digit k _ _ _ e
      by_cases h : (a*r+b)%3=1
      · apply (ih ha hc ?_).2
        funext n
        have g := congrFun eq (3*n+r)
        unfold traceAt at g
        rw [next_one _ _ _ _ h,next_one _ _ _ _ (e.symm.trans h)] at g
        exact Bool.not_inj g
      have h2 : (a*r+b)%3=2 := by omega
      have g : traceAt (2*a) (2*((a*r+b)/3)+1) = traceAt (2*c) (2*((c*r+d)/3)+1) := by
        funext n
        have f := congrFun eq (3*n+r)
        unfold traceAt at f
        rw [next_two _ _ _ _ h2,next_two _ _ _ _ (e.symm.trans h2)] at f
        exact Bool.not_inj f
      have hh := (ih (by omega : (2*a)%3 ≠ 0) (by omega : (2*a)%3=(2*c)%3) g).2
      exact Nat.ModEq.cancel_left_of_coprime
        (show Nat.Coprime (3^k) 2 from Nat.Coprime.pow_left k (by decide))
        (Nat.ModEq.add_right_cancel' 1 hh)
    obtain ⟨r,u,v⟩ : ∃ r, (a*r+b)%3 ≠ 0 ∧ (a*(r+1)+b)%3 ≠ 0 := by
      by_cases h : b%3=0
      · exact ⟨1,by omega,by omega⟩
      by_cases g : (a+b)%3=0
      · exact ⟨2,by omega,by omega⟩
      exact ⟨0,by omega,by omega⟩
    have p := child r u
    have t := child (r+1) v
    rw [show a*(r+1)+b=a*r+b+a by ring,show c*(r+1)+d=c*r+d+c by ring] at t
    have s := p.add_left_cancel t
    exact ⟨s,(s.mul_right r).add_left_cancel p⟩

theorem rigid (ha : a%3 ≠ 0) (hc : a%3=c%3)
    (eq : traceAt a b = traceAt c d) : a=c ∧ b=d := by
  let k := a+b+c+d
  have h : a+b+c+d < 3^k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) k)
  have e := congruences k ha hc eq
  exact ⟨e.1.eq_of_lt_of_lt (by omega) (by omega),e.2.eq_of_lt_of_lt (by omega) (by omega)⟩

end Complementary
