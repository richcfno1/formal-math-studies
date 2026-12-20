import Ancestors

namespace SQ
open Finset

theorem permute {M p : ℕ} (h : M.Coprime p) (hM : 0 < M) (d : ℕ)
    {A : Type} [AddCommMonoid A] (H : ℕ → A) :
    ∑ i ∈ range M, H ((p*i+d)%M) = ∑ i ∈ range M, H i := by
  let f i := (p*i+d)%M
  have inj : Set.InjOn f ↑(range M) := by
    intro a ha b hb e
    have em : p*a+d ≡ p*b+d [MOD M] := e
    exact ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl d) em).cancel_left_of_coprime h).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  have im : (range M).image f = range M := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ hM)
    · rw [card_image_of_injOn inj]
  rw [← sum_image (f:=H) inj,im]

theorem ratio_bound (k : ℕ) : (k+2)*2^k ≤ 2*3^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,pow_succ]
    nlinarith [Nat.zero_le (k*2^k)]

theorem not_multiple {p : ℕ} (hp : Nat.Coprime 3 p) : p%3 ≠ 0 := by
  intro hh
  have h := hp.gcd_eq_one
  rw [Nat.gcd_rec,hh] at h
  simp at h

def hit (p i : ℕ) := if t i = t (i+p) then 0 else 1

theorem many_hits {p : ℕ} (hp : Nat.Coprime 3 p) (N : ℕ) :
    N ≤ 10*(∑ i ∈ range N, hit p i)+9 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h : 10 ≤ N
    · obtain ⟨n,rfl⟩ : ∃ n, N=n+10 := ⟨N-10,by omega⟩
      have hy : ¬ Agree t n p 10 := fun e => by
        have := t_short e (not_multiple hp)
        omega
      unfold Agree at hy
      push Not at hy
      obtain ⟨j,hj,he⟩ := hy
      have hf : hit p (n+j) = 1 := ite_eq_right he
      have hb : 1 ≤ ∑ i ∈ range 10, hit p (n+i) :=
        hf ▸ single_le_sum (f:=fun i => hit p (n+i)) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)
      rw [sum_range_add]
      have := ih n (by omega)
      omega
    · omega

def cut (k p j : ℕ) : ℕ :=
  if t j ≠ t (j+p) ∧ back k j = back k (j+p) then 1 else 0

theorem many_cuts {p : ℕ} (hp : Nat.Coprime 3 p) :
    ∃ k : ℕ, 3^k ≤ 40 * ∑ j ∈ range (3^k), cut k p j := by
  let k := 80*p
  refine ⟨k,?_⟩
  have h1 := many_hits hp (3^k)
  have h2 := (profile_t k).gap_sum p
  have h3 : ∑ i ∈ range (3^k), hit p i ≤
      ∑ i ∈ range (3^k), (cut k p i + (back k (i+p)-back k i)) := by
    apply sum_le_sum
    intro i _
    have h := back_mono k (Nat.le_add_right i p)
    by_cases e : t i = t (i+p)
    · simp [hit,e]
    · by_cases f : back k i = back k (i+p)
      · simp [hit,cut,e,f]
      · simp [hit,cut,e,f];omega
  rw [sum_add_distrib,h2] at h3
  have h4 := ratio_bound k
  rw [show k+2=80*p+2 by rfl,add_mul,mul_assoc] at h4
  have h5 : 0 < p*2^k := Nat.mul_pos (Nat.pos_of_ne_zero (by
    intro h
    exact not_multiple hp (by simp [h]))) (Nat.pow_pos (by decide))
  omega

theorem certified {k p j : ℕ} (hc : cut k p j = 1) (q : ℕ) :
    t (3^k*q+j) ≠ t (3^k*q+j+p) := by
  unfold cut at hc
  split at hc
  · rename_i h
    rw [add_assoc,t_shift,t_shift,h.2]
    simpa using h.1
  · contradiction

end SQ
