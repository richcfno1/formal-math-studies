import CylSharp

/-!
# Cross-color exponents directly from binary words

An arbitrary k-element support in [0,k+h) can be used without
normalizing its first site. Conversely every lift gives such a support.
-/

namespace Cylinder
open Finset

def cross (N : ℕ) (W : Finset ℕ) (d : ℕ) : ℕ :=
  ∑ x ∈ W, if (x+d)%N ∈ W then 0 else 1

variable {k h d : ℕ} (A : Profile k h) (x : ℕ → ℕ)

theorem target (hs : StrictMono x) (hb : ∀ i < k, x i < k+h)
    (hp : ∀ i, x (i+k) = x i + (k+h)) (hx : ∀ i r, x (i+r) = x i + arc A i r)
    {i : ℕ} (hi : i < k) (hd : d < k+h) :
    (x i + d) % (k+h) ∈ (range k).image x ↔ ∃ r < k, d = arc A i r := by
  have hm : (x i + d) % (k+h) = if x i + d < k+h then x i + d else x i + d - (k+h) := by
    split
    · next h => exact Nat.mod_eq_of_lt h
    · have := hb i hi
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hm, mem_image]
  constructor
  · rintro ⟨j,hj,he⟩
    have hj' := mem_range.mp hj
    split at he
    · have hj'' : i ≤ j := hs.le_iff_le.mp (by omega)
      refine ⟨j-i,by omega,?_⟩
      have := hx i (j-i)
      rw [Nat.add_sub_of_le hj''] at this
      omega
    · have hj'' : j < i := hs.lt_iff_lt.mp (by omega)
      refine ⟨j+k-i,by omega,?_⟩
      have := hx i (j+k-i)
      rw [Nat.add_sub_of_le (by omega), hp] at this
      omega
  · rintro ⟨r,hr,rfl⟩
    rw [← hx]
    by_cases ht : i+r < k
    · exact ⟨i+r,mem_range.mpr ht,(ite_eq_left (hb _ ht)).symm⟩
    have he := hp (i+r-k)
    rw [Nat.sub_add_cancel (by omega)] at he
    refine ⟨i+r-k,mem_range.mpr (by omega),?_⟩
    split <;> omega

theorem cross_spectrum (hs : StrictMono x) (hb : ∀ i < k, x i < k+h)
    (hp : ∀ i, x (i+k) = x i + (k+h)) (hx : ∀ i r, x (i+r) = x i + arc A i r)
    (hd : d < k+h) : spectrum A d = cross (k+h) ((range k).image x) d := by
  have he (i : ℕ) (hi : i ∈ range k) :
      (if (x i+d)%(k+h) ∈ (range k).image x then 0 else 1) +
        (∑ r ∈ range k, if d = arc A i r then 1 else 0) = 1 := by
    by_cases h : (x i+d)%(k+h) ∈ (range k).image x
    · rw [ite_eq_left h, zero_add]
      obtain ⟨r,hr,rfl⟩ := (target A x hs hb hp hx (mem_range.mp hi) hd).mp h
      rw [sum_eq_single_of_mem r (mem_range.mpr hr)]
      · simp
      · exact fun s _ hne => ite_eq_right fun e => hne ((arc_strict A i).injective e.symm)
    · rw [ite_eq_right h]
      have hz := (target A x hs hb hp hx (mem_range.mp hi) hd).not.mp h
      push Not at hz
      rw [sum_eq_zero (fun r hr => ite_eq_right (hz r (mem_range.mp hr))), add_zero]
  apply Nat.add_right_cancel (m := hits A d)
  rw [spectrum_hits A hd, cross, sum_image hs.injective.injOn, hits, ← sum_add_distrib]
  rw [sum_congr rfl he]
  simp

theorem word_support :
    ∃ W ⊆ range (k+h), W.card = k ∧ ∀ d < k+h, spectrum A d = cross (k+h) W d := by
  let y (i : ℕ) := i + A.p i
  have hs : StrictMono y := fun i j hij => Nat.add_lt_add_of_lt_of_le hij (A.mono hij.le)
  have hb : ∀ i < k, y i < k+h := by
    intro i hi
    simpa [arc,gaps,y,A.origin] using arc_bound A 0 hi
  refine ⟨(range k).image y,?_,by rw [card_image_of_injective _ hs.injective, card_range],?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (hb _ (mem_range.mp hi))
  intro d hd
  apply cross_spectrum A y hs hb _ _ hd
  · intro i
    unfold y
    rw [A.period]
    omega
  · intro i r
    have := gap_add A i r
    unfold y arc
    omega

theorem lift_to_profile (hs : StrictMono x)
    (hp : ∀ i, x (i+k) = x i + (k+h)) :
    ∃ P : Profile k h, ∀ i r, x (i+r) = x i + arc P i r := by
  let p (i : ℕ) := x i - (x 0 + i)
  have hx (i : ℕ) : x i = x 0 + i + p i := by
    have hi : x 0 + i ≤ x i := by
      induction i with
      | zero => simp
      | succ i ih =>
        have := hs (show i < i+1 by omega)
        omega
    unfold p
    omega
  have hm : Monotone p := by
    apply monotone_nat_of_le_succ
    intro i
    have := hs (show i < i+1 by omega)
    have := hx i
    have := hx (i+1)
    omega
  have he (i : ℕ) : p (i+k) = p i + h := by
    have := hp i
    have := hx i
    have := hx (i+k)
    omega
  refine ⟨⟨p,by simp [p],hm,he⟩,?_⟩
  intro i r
  change x (i+r) = x i + (r + (p (i+r) - p i))
  have := hx i
  have := hx (i+r)
  have := hm (Nat.le_add_right i r)
  omega

theorem word_realization (hk : 0 < k) (W : Finset ℕ) (hw : W ⊆ range (k+h))
    (hc : W.card = k) : ∃ P : Profile k h, ∀ d < k+h, spectrum P d = cross (k+h) W d := by
  let f (i : ℕ) := W.orderEmbOfFin hc ⟨i%k,Nat.mod_lt i hk⟩
  let y (i : ℕ) := (i/k)*(k+h) + f i
  have hf (i : ℕ) : f i ∈ W := orderEmbOfFin_mem W hc _
  have hb (i : ℕ) (hi : i < k) : y i = f i := by
    simp [y,Nat.div_eq_of_lt hi]
  have hs : StrictMono y := by
    apply strictMono_nat_of_lt_succ
    intro i
    by_cases he : (i+1)/k = i/k
    · unfold y
      rw [he]
      apply Nat.add_lt_add_left
      apply (W.orderEmbOfFin hc).strictMono
      change i%k < (i+1)%k
      have := Nat.mod_add_div i k
      have hx := Nat.mod_add_div (i+1) k
      rw [he] at hx
      omega
    · have hi : i/k+1 ≤ (i+1)/k := by
        have : i/k ≤ (i+1)/k := Nat.div_le_div_right (by omega)
        omega
      have hx := Nat.mul_le_mul_right (k+h) hi
      rw [add_mul, one_mul] at hx
      have := mem_range.mp (hw (hf i))
      unfold y
      omega
  have hp (i : ℕ) : y (i+k) = y i + (k+h) := by
    unfold y f
    simp only [Nat.add_mod_right, Nat.add_div_right _ hk, add_mul, one_mul]
    omega
  obtain ⟨P,hx⟩ := lift_to_profile y hs hp
  have he : (range k).image y = W := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      rw [hb _ (mem_range.mp hi)]
      exact hf _
    rw [hc, card_image_of_injective _ hs.injective, card_range]
  refine ⟨P, fun d hd => ?_⟩
  rw [← he]
  exact cross_spectrum P y hs (fun i hi => by rw [hb i hi]; exact mem_range.mp (hw (hf i)))
    hp hx hd

end Cylinder
