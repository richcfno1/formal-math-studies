import Cubic

noncomputable section
namespace Twos
open scoped Classical


variable {a b n i j c h H q r : ℕ}

theorem twos_count (h : ℕ) (hq : Odd q) : (2^h*q).factorization 2 = h := by
  rw [Nat.factorization_mul (by positivity) hq.pos.ne',add_apply,
    Nat.factorization_eq_zero_of_not_dvd hq.not_two_dvd_nat,add_zero,
    Nat.factorization_pow_self Nat.prime_two]

theorem split_unique (he : 2^h*q=2^H*r) (hq : Odd q) (hr : Odd r) : h=H ∧ q=r := by
  have hu : h=H := by rw [← twos_count h hq,he,twos_count H hr]
  subst H
  exact ⟨rfl,Nat.mul_left_cancel (by positivity) he⟩

theorem nonpower (h : ℕ) (hq : 3 ≤ q) (ho : Odd q) : ¬ ∃ d, 2^h*q=2^d := by
  rintro ⟨d,hd⟩
  have := (split_unique (hd.trans (mul_one _).symm) ho (by exact ⟨0,rfl⟩)).2
  omega

theorem Build.gap (e : Build n c) (h : ¬ ∃ d, n=2^d) : 4*n ≤ 3*2^c := by
  induction e with
  | two => exact (h ⟨1,rfl⟩).elim
  | @add a b i j ea eb _ _ =>
    obtain ⟨ha,_,da⟩ := ea.lower
    obtain ⟨hb,_,db⟩ := eb.lower
    have hu : 4 ≤ a ∨ 4 ≤ b := by
      by_contra hf
      exact h ⟨2,by norm_num;omega⟩
    rw [pow_add]
    have := Nat.mul_le_mul ea.upper eb.upper
    rcases hu with hu|hu <;> nlinarith
  | @mul a b i j ea eb ha hb =>
    rw [pow_add]
    by_cases hu : ∃ d, a=2^d
    · have hv : ¬ ∃ d, b=2^d := by
        rintro ⟨f,hf⟩
        obtain ⟨d,hd⟩ := hu
        exact h ⟨d+f,by rw [hd,hf,pow_add]⟩
      rw [mul_left_comm,mul_left_comm 3]
      exact Nat.mul_le_mul ea.upper (hb hv)
    · rw [← mul_assoc,← mul_assoc]
      exact Nat.mul_le_mul (ha hu) eb.upper

theorem rho_two (e : Build (2^h*q) c) (hq : 3 ≤ q) (ho : Odd q) :
    2 ≤ rho (2^h*q) c := by
  have hu := Nat.pow_le_pow_left (e.gap (nonpower h hq ho)) 3
  rw [mul_pow 4,mul_pow 3] at hu
  unfold rho
  rw [Nat.le_div_iff_mul_le (by positivity)]
  omega

/-- A build can release t powers of two while keeping its core inexpensive. -/
def Core (n c : ℕ) : Prop :=
  ∃ h q y t : ℕ, 3 ≤ q ∧ Odd q ∧ Build (2^h*q) y ∧ n = 2^(h+t)*q ∧
    y+t ≤ c ∧ 2*h+1 ≤ y + rho (2^h*q) y

theorem core_scale (ha : Core a i) (eq : b=2^h) (hle : h ≤ j) :
    Core (a*b) (i+j) := by
  obtain ⟨k,q,y,t,hq,ho,e,hx,hy,hr⟩ := ha
  exact ⟨k,q,y,t+h,hq,ho,e,by rw [hx,eq,← add_assoc,pow_add 2 (k+t)];ring,
    by omega,hr⟩

theorem core_mul (ha : Core a i) (hb : Core b j) : Core (a*b) (i+j) := by
  obtain ⟨k,q,y,t,hq,ho,e,hx,hy,hr⟩ := ha
  obtain ⟨l,r,z,u,hr',ho',f,hx',hy',hw⟩ := hb
  have hm := rho_mul e f
  have hz : (2^k*q)*(2^l*r) = 2^(k+l)*(q*r) := by rw [pow_add];ring
  have eg := e.mul f
  rw [hz] at eg hm
  have he := rho_two e hq ho
  have hf := rho_two f hr' ho'
  have hh : rho (2^k*q) y + rho (2^l*r) z ≤ rho (2^(k+l)*(q*r)) (y+z) := by
    nlinarith
  refine ⟨k+l,q*r,y+z,t+u,by nlinarith,ho.mul ho',eg,?_,by omega,by omega⟩
  rw [hx,hx',show k+l+(t+u) = k+t+(l+u) by omega,pow_add 2 (k+t)]
  ring

theorem core_sum (ea : Build a i) (eb : Build b j) (h : b ≤ a) :
    (∃ d, a+b=2^d) ∨ Core (a+b) (i+j) := by
  have ha := ea.lower.1
  obtain ⟨k,q,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd (show a+b ≠ 0 by omega)
  by_cases hq : q=1
  · exact Or.inl ⟨k,by rw [he,hq,mul_one]⟩
  have h3 : 3 ≤ q := by obtain ⟨m,hm⟩ := ho;omega
  have hs := sum_bound ea eb h he h3
  have e := ea.add eb
  rw [he] at e hs
  exact Or.inr ⟨k,q,i+j,0,h3,ho,e,he,le_rfl,hs⟩

theorem compress (e : Build n c) : (∃ d, n=2^d) ∨ Core n c := by
  induction e with
  | two => exact Or.inl ⟨1,rfl⟩
  | @add a b i j ea eb _ _ =>
    rcases le_total b a with h|h
    · exact core_sum ea eb h
    · rw [add_comm a,add_comm i]
      exact core_sum eb ea h
  | @mul a b i j ea eb ha hb =>
    rcases ha with ⟨k,hk⟩|ha <;> rcases hb with ⟨l,hl⟩|hb
    · exact Or.inl ⟨k+l,by rw [hk,hl,pow_add]⟩
    · rw [mul_comm a,add_comm i]
      exact Or.inr <| core_scale hb hk <| (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        (hk ▸ ea.upper)
    · exact Or.inr <| core_scale ha hl <| (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        (hl ▸ eb.upper)
    · exact Or.inr <| core_mul ha hb

end Twos
