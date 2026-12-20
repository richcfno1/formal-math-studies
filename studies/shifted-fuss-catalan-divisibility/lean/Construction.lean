import Carry

noncomputable section
namespace Ballot
open Finset Filter Topology

variable {q b k c n h u N j : ℕ} {s : Finset ℕ}

theorem odd_product [NeZero q] (ho : Odd s.card)
    (hp : ∀ p ∈ s, (p : ZMod q) = -1) : q ∣ P s + 1 := by
  rw [← ZMod.natCast_eq_zero_iff,P,Nat.cast_add,Nat.cast_one,Nat.cast_prod]
  have he : (∏ p ∈ s, (p:ZMod q)) = ∏ _ ∈ s, (-1:ZMod q) := prod_congr rfl hp
  rw [he,prod_const,ho.neg_one_pow,neg_add_cancel]

theorem construct_n (hb : 0 < b) (hc : c = b+k)
    (hq : b*u.factorial*h ∣ P s + 1) :
    ∃ n : ℕ, b*n = c*P s+k ∧ u.factorial*(c*h) ∣ n+1 := by
  obtain ⟨d,hd⟩ := hq
  have hd' : 0 < d := by
    by_contra! hn
    rw [show d = 0 by omega,mul_zero] at hd
    omega
  have hh : 0 < h := by
    by_contra! hn
    rw [show h = 0 by omega,mul_zero,zero_mul] at hd
    omega
  have hc' : 0 < c := by omega
  have he : 0 < u.factorial*(c*h)*d := by have := Nat.factorial_pos u;positivity
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [Nat.succ_eq_add_one] at hn
  have eq : b*(n+1)=c*(P s+1) := by rw [← hn,hd];ring
  rw [mul_add,mul_add,mul_one,mul_one] at eq
  exact ⟨n,by omega,d,hn.symm⟩

theorem large_n (hb : 0 < b) (hbc : b ≤ c) (he : b*n = c*P s+k)
    (ho : Odd s.card) (hs : ∀ p ∈ s, N < p ∧ p.Prime) :
    N < n ∧ k < b*n := by
  obtain ⟨p,hp⟩ := card_pos.mp ho.pos
  have hpos : 0 < P s := prod_pos fun t ht => (hs t ht).2.pos
  have hp' := Nat.le_of_dvd hpos (show p ∣ P s from dvd_prod_of_mem _ hp)
  have hc : 0 < c*P s := mul_pos (hb.trans_le hbc) hpos
  have h₁ : P s ≤ n := Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ hbc).trans
    (by rw [he];omega)) hb
  exact ⟨(hs p hp).1.trans_le (hp'.trans h₁),by omega⟩

theorem divisibility (hb : 0 < b) (hc : 0 < c) (hh : 0 < h)
    (he : b*n = c*P s+k) (hf : u.factorial*(c*h) ∣ n+1)
    (ho : Odd s.card) (hs : ∀ p ∈ s, 8*u*k < p ∧ c*h < p ∧ p.Prime ∧ region b c u s p)
    (hj : 0 < j) (hju : j ≤ u) :
    h*(b*n-k) ∣ ((j+1)*n).choose n := by
  have hp (p : ℕ) (h : p ∈ s) := (hs p h).2.2.1
  have hco : (c*h).Coprime (P s) := by
    apply Nat.Coprime.prod_right
    intro p h₁
    apply Nat.Coprime.symm
    rw [(hp _ h₁).coprime_iff_not_dvd]
    exact fun hd => (hs _ h₁).2.1.not_ge (Nat.le_of_dvd (mul_pos hc hh) hd)
  rw [he,Nat.add_sub_cancel,show h*(c*P s)=c*h*P s by ring,add_mul,one_mul]
  apply hco.mul_dvd_of_dvd_of_dvd
  · exact fixed_factor hj (dvd_trans
      (mul_dvd_mul_right (Nat.dvd_factorial hj hju) _) hf)
  · apply Finset.prod_primes_dvd _ (fun p h => Nat.prime_iff.mp (hp p h))
    intro p h
    exact region_carry hb he hj hju (hp p h) ho.pos (hs p h).1 (hs p h).2.2.2

theorem prescribed (hb : 0 < b) (hh : 0 < h) (hu : 0 < u) (k N : ℕ) :
    ∃ n > N, k < b*n ∧ u.factorial*((b+k)*h) ∣ n+1 ∧
      ∀ a : ℕ, 2 ≤ a → a ≤ u+1 → h*(b*n-k) ∣ (a*n).choose n := by
  let q := b*u.factorial*h
  have : NeZero q := ⟨(mul_pos (mul_pos hb (Nat.factorial_pos u)) hh).ne'⟩
  obtain ⟨s,ho,hs⟩ := select_primes (q:=q) hb (Nat.le_add_right b k)
    hu (N+8*u*k+(b+k)*h)
  have hq := odd_product (q:=q) ho (fun p hp => (hs p hp).2.2.1)
  obtain ⟨n,he,hf⟩ := construct_n (u:=u) (h:=h) (k:=k) hb rfl hq
  obtain ⟨h₁,h₂⟩ := large_n (N:=N) hb (by omega) he ho
    (fun p hp => ⟨by have := (hs p hp).1;omega,(hs p hp).2.1⟩)
  refine ⟨n,h₁,h₂,hf,?_⟩
  rintro (_|j) ha hu'
  · omega
  apply divisibility hb (by omega) hh he hf ho _ (by omega) (by omega)
  intro p hp
  obtain ⟨hg,hp',_,hr⟩ := hs p hp
  exact ⟨by omega,by omega,hp',hr⟩

end Ballot
