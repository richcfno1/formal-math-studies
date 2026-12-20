import Bounds
namespace Trail
noncomputable section
open Nat
variable {b i j k : ℕ}

theorem remove (hb : 1<b) (k j : ℕ) : trunc b k / b^j = trunc b (k-j) := by
  have ht : trunc b k < b^k :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (positive hb)) (trunc_lt hb k)
  rcases le_total k j with le|ge
  · rw [Nat.div_eq_of_lt (ht.trans_le (Nat.pow_le_pow_right (by omega) le)),
      Nat.sub_eq_zero_of_le le]
    simp [trunc]
  have eq : b^k = b^(k-j)*b^j := by rw [←pow_add,Nat.sub_add_cancel ge]
  have hu : 0<b^j := by positivity
  apply le_antisymm
  · rw [trunc_max hb]
    apply lt_of_mul_lt_mul_right _ hu.le
    rw [←eq,mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) (trunc_lt hb k)
  · rw [Nat.le_div_iff_mul_le hu,trunc_max hb,eq,←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (trunc_lt hb _) hu

theorem prefix_iff (hb : 1<b) (k j : ℕ) :
    Z b (b^k)/b^j = trunc b (k-j) ↔
    ∀ p ∈ b.primeFactors, loss b p*(trunc b (k-j)*b^j)+σ p (b^k) ≤ b^k := by
  rw [←criterion hb,←Nat.le_div_iff_mul_le (show 0<b^j by positivity)]
  have h := Nat.div_le_div_right (upper hb k) (c:=b^j)
  rw [remove hb] at h
  exact ⟨fun e => e.ge,fun l => le_antisymm h l⟩

theorem prefix_eq (hb : 1<b) (hk : 0<k) (hj : b*k ≤ b^j) :
    Z b (b^k)/b^j = trunc b (k-j) := by
  rcases le_total k j with le|ge
  · rw [←remove hb]
    have e : trunc b k / b^j = 0 := by
      rw [remove hb,Nat.sub_eq_zero_of_le le]
      simp [trunc]
    exact le_antisymm (Nat.div_le_div_right (upper hb k)) (by rw [e];exact Nat.zero_le _)
  rw [prefix_iff hb]
  intro p hp
  have a := lt_of_le_of_lt (Nat.mul_le_mul_right _ (bounded hp)) (trunc_lt hb (k-j))
  have h := Nat.mul_le_mul_right (b^j) (show loss b p*trunc b (k-j)+1 ≤ b^(k-j) from a)
  rw [Nat.add_mul,one_mul,←pow_add,Nat.sub_add_cancel ge,mul_assoc] at h
  exact le_trans (Nat.add_le_add_left ((powerBound hp hk).le.trans hj) _) h

theorem cutoff (hb : 1<b) (h : len b k + 1 ≤ i) : b*k < b^i := by
  have hl : k < b^len b k := (digits_length_le_iff hb k).mp le_rfl
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by omega) h)
  rw [pow_succ']
  exact Nat.mul_lt_mul_of_pos_left hl (by omega)

theorem agreement (hb : 1<b) (hk : 0<k) (hi : len b k+1 ≤ i) :
    digit b (Z b (b^k)) i = digit b (trunc b k) i := by
  rw [digit,digit,prefix_eq hb hk (cutoff hb hi).le,remove hb]

theorem conjecture23 (hb : 1<b) (hk : 0<k) : (unequal b k).card ≤ len b k+1 := by
  apply le_trans (b:= (Finset.range (len b k+1)).card) (Finset.card_le_card _) (by simp)
  intro i h
  obtain ⟨_,ne⟩ := Finset.mem_filter.mp h
  apply Finset.mem_range.mpr
  exact lt_of_not_ge (fun hi => ne (agreement hb hk hi).symm)

end
end Trail
