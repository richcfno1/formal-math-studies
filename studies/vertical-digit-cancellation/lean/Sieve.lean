import Digits
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

namespace Vertical
namespace Sieve

open Finset

def box (K : ℕ) := Ioc 0 K ×ˢ Ioc 0 K

def doubles (K d : ℕ) := (box (K/d)).image (fun (u,v) => (d*u,d*v))

def threes (K : ℕ) := (Ioc 0 (K/3) ×ˢ Ioc 0 K).image (fun (u,v) => (3*u,v))

def tail (K : ℕ) := (Ioc 3 K).biUnion (doubles K)

def bad (K : ℕ) := box (K/4) ∪ threes K ∪ doubles K 2 ∪ tail K

def pairs (K : ℕ) := box K \ bad K

theorem pair_spec {K u v : ℕ} (e : (u,v) ∈ pairs K) :
    0 < u ∧ 0 < v ∧ u ≤ K ∧ v ≤ K ∧ K ≤ 4*(u+v) ∧ ¬3 ∣ u ∧ u.Coprime v := by
  simp only [pairs,bad,box,mem_sdiff,mem_product,mem_union,mem_Ioc,not_or] at e
  rcases e with ⟨⟨⟨pu,hu⟩,pv,hv⟩,⟨⟨size,three⟩,two⟩,rest⟩
  have nt : ¬3 ∣ u := by
    rintro ⟨w,rfl⟩
    apply three
    exact mem_image.mpr ⟨(w,v),mem_product.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,
      mem_Ioc.mpr ⟨pv,hv⟩⟩,rfl⟩
  refine ⟨pu,pv,hu,hv,by omega,nt,?_⟩
  have shared {d : ℕ} (pd : 0 < d) (du : d ∣ u) (dv : d ∣ v) : (u,v) ∈ doubles K d := by
    obtain ⟨w,rfl⟩ := du
    obtain ⟨z,rfl⟩ := dv
    apply mem_image.mpr
    refine ⟨(w,z),mem_product.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,mem_Ioc.mpr ⟨?_,?_⟩⟩,rfl⟩
    · exact Nat.pos_of_mul_pos_left pu
    · exact (Nat.le_div_iff_mul_le pd).mpr (by rwa [mul_comm])
    · exact Nat.pos_of_mul_pos_left pv
    · exact (Nat.le_div_iff_mul_le pd).mpr (by rwa [mul_comm])
  have pos := Nat.gcd_pos_of_pos_left v pu
  have div := Nat.gcd_dvd_left u v
  have multiple := shared pos div (Nat.gcd_dvd_right u v)
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra ne
  rcases (show u.gcd v = 2 ∨ u.gcd v = 3 ∨ 3 < u.gcd v by omega) with h|h|h
  · exact two (h ▸ multiple)
  · exact nt (h ▸ div)
  · exact rest (mem_biUnion.mpr ⟨_,mem_Ioc.mpr ⟨h,(Nat.gcd_le_left v pu).trans hu⟩,multiple⟩)

theorem step (K m : ℕ) (p : 0 < m) :
    (K/(m+1))*(K/(m+1)) + K^2/(m+1) ≤ K^2/m := by
  have h : (K/(m+1))*(K/(m+1))*(m+1) ≤ K^2/(m+1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    nlinarith [Nat.mul_self_le_mul_self (Nat.div_mul_le_self K (m+1))]
  apply (Nat.le_div_iff_mul_le p).mpr
  nlinarith [Nat.div_mul_le_self (K^2) (m+1)]

theorem telescoping (K m : ℕ) (hm : 3 ≤ m) :
    (∑ d ∈ Ioc 3 m, (doubles K d).card) + K^2/m ≤ K^2/3 := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [← insert_Ioc_right_eq_Ioc_add_one hm,sum_insert (by simp)]
    have card : (doubles K (m+1)).card ≤ (K/(m+1))*(K/(m+1)) := by
      simpa [box,doubles] using (card_image_le (s := box (K/(m+1)))
        (f := fun (u,v) => ((m+1)*u,(m+1)*v)))
    have := step K m (by omega)
    omega

theorem enough (K : ℕ) : K*K ≤ 48*(pairs K).card := by
  have h₀ : (box (K/4)).card * 16 ≤ K*K := by
    simp only [box,card_product,Nat.card_Ioc,Nat.sub_zero]
    nlinarith [Nat.mul_self_le_mul_self (Nat.div_mul_le_self K 4)]
  have h₁ : (threes K).card * 3 ≤ K*K := by
    have q : (threes K).card ≤ K/3*K := by
      unfold threes
      refine card_image_le.trans ?_
      simp
    nlinarith [Nat.mul_le_mul_right K (Nat.div_mul_le_self K 3)]
  have h₂ : (doubles K 2).card * 4 ≤ K*K := by
    have q : (doubles K 2).card ≤ K/2*(K/2) := by
      unfold doubles
      refine card_image_le.trans ?_
      simp [box]
    nlinarith [Nat.mul_self_le_mul_self (Nat.div_mul_le_self K 2)]
  have h₃ : (tail K).card * 3 ≤ K*K := by
    by_cases p : 3 ≤ K
    · have q : (tail K).card ≤ ∑ d ∈ Ioc 3 K, (doubles K d).card := card_biUnion_le
      have z := telescoping K K p
      rw [pow_two] at z
      have := Nat.zero_le (K*K/K)
      omega
    · simp [tail,Ioc_eq_empty (by omega : ¬3 < K)]
  have h₄ := card_union_le (box (K/4)) (threes K)
  have h₅ := card_union_le (box (K/4) ∪ threes K) (doubles K 2)
  have h₆ := card_union_le (box (K/4) ∪ threes K ∪ doubles K 2) (tail K)
  have h₇ := card_sdiff_add_card_inter (box K) (bad K)
  have h₈ : (box K ∩ bad K).card ≤ (bad K).card := card_le_card inter_subset_right
  have h₉ : (box K).card = K*K := by simp [box]
  unfold pairs bad
  unfold bad at h₇ h₈
  omega

end Sieve
end Vertical
