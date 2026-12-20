import Orders
open Finset
namespace PartialSums
variable {ι : Type} {b p : ℕ} {s : Finset ι} {K : ι → ℕ}

def multiplicityAt (b p : ℕ) (s : Finset ι) (K : ι → ℕ) :=
  (Nat.multinomial s (fun i => read b p (K i))).factorization p

def Survives (b p : ℕ) (s : Finset ι) (K : ι → ℕ) : Prop :=
  Nat.multinomial s (fun i => read b p (K i)) % p ≠ 0

theorem mult_zero (hp : p.Prime) : Survives b p s K ↔ multiplicityAt b p s K = 0 := by
  unfold Survives multiplicityAt
  rw [Ne,← Nat.dvd_iff_mod_eq_zero,hp.dvd_iff_one_le_factorization (Nat.multinomial_pos _ _).ne']
  omega

theorem reduce (hb : 2 ≤ b) (hp : p.Prime) (hr : Rows b p s K) :
    multiplicityAt b p s K = 0 ↔ mass b s K < p ∧ multiplicityAt b p s (drop b K) = 0 := by
  let f i := read b p (K i/b)
  let d i := K i % b
  have hh := stripping hp s f d (by intro i hi; simpa [d] using hr i hi 0)
  have he : (fun i => d i + p * f i) = (fun i => read b p (K i)) :=
    funext fun _ => (readStep hb _ _).symm
  rw [he] at hh
  change multiplicityAt b p s K =
    multiplicityAt b p s (drop b K) + mass b s K / p +
    (ord p (mass b s K / p + s.sum f) - ord p (s.sum f)) at hh
  rw [hh]
  by_cases h : mass b s K < p
  · rw [Nat.div_eq_of_lt h,zero_add,Nat.sub_self]
    simp [h]
  · have hu := Nat.div_pos (not_lt.mp h) hp.pos
    omega

theorem zeroTotal (hp : p.Prime) (h : s.sum K = 0) :
    multiplicityAt b p s K = 0 ∧ Clear b p s K := by
  have hh := sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ s) => Nat.zero_le (K i)) |>.mp h
  constructor
  · have h0 : ∑ i ∈ s, read b p (K i) = 0 := sum_eq_zero fun i hi => by rw [hh i hi,read_zero]
    have h1 := factorialRatio p s (fun i => read b p (K i))
    rw [h0,show ord p 0 = 0 by simp [ord]] at h1
    exact (Nat.add_eq_zero_iff.mp h1).2
  · intro j
    exact (sum_eq_zero fun i hi => by rw [hh i hi,atZero]).trans_lt hp.pos

theorem carry {K : ι → ℕ} (hb : 2 ≤ b) (hp : p.Prime) (hr : Rows b p s K) :
    multiplicityAt b p s K = 0 ↔ Clear b p s K := by
  by_cases h : s.sum K = 0
  · exact iff_of_true (zeroTotal hp h).1 (zeroTotal hp h).2
  · rw [reduce hb hp hr,clearStep,carry hb hp hr.shrink]
termination_by s.sum K
decreasing_by exact smaller hb (Nat.pos_of_ne_zero h)

theorem criterion (hb : 2 ≤ b) (hp : p.Prime) (hr : Rows b p s K) :
    Survives b p s K ↔ Clear b p s K :=
  (mult_zero hp).trans (carry hb hp hr)

end PartialSums
