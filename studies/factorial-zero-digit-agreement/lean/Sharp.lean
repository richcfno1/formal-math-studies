import Journal
namespace Trail
noncomputable section
open Nat

theorem general_eta {b k : ℕ} (hb : 1<b) (hk : 0<k) : η b k ≤ len b k+1 := by
  let j := len b k+1
  have u := prefix_eq hb hk (cutoff hb (le_refl j)).le
  rw [←remove hb] at u
  have l := Nat.div_add_mod (Z b (b^k)) (b^j)
  rw [u] at l
  have r := Nat.div_add_mod (trunc b k) (b^j)
  have t := Nat.mod_lt (trunc b k) (show 0<b^j by positivity)
  unfold η len
  apply (digits_length_le_iff hb _).mpr
  change α b k < b^j
  unfold α
  have x : trunc b k < b^j + Z b (b^k) := by
    linarith only [l,r,t,Nat.zero_le (Z b (b^k) % b^j)]
  exact Nat.sub_lt_right_of_lt_add (upper hb k) x

theorem match_test {b p k : ℕ} (hb : 1<b) (hs : Squarefree b) (hp : Largest b p)
    (hk : 0<k) : η b k = len b k+1 ↔ b^(len b k)*(p-1) < σ p (b^k) := by
  have h := general_eta hb hk
  rw [←not_le,←gap_test hb hs hp]
  omega

set_option exponentiation.threshold 10000

theorem two_bad : (disagreements 2310 2309).card = 2 := by
  rw [count_eq (by decide)]
  have h := conjecture23 (b:=2310) (k:=2309) (by decide) (by decide)
  rw [example26.2] at h
  apply le_antisymm h
  suffices ({0,1} : Finset ℕ) ⊆ unequal 2310 2309 from
    le_trans (by decide) (Finset.card_le_card this)
  have e : Z 2310 (2310^2309) = trunc 2310 2309 - 2569 := by
    have g := counter
    unfold α at g
    omega
  have l := largest_den sq largest
  intro i hi
  apply Finset.mem_filter.mpr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rw [e,trunc,l]
  rcases hi with rfl|rfl <;> decide +kernel

theorem sharp : (disagreements 2310 2309).card = len 2310 2309+1 ∧
    η 2310 2309 = len 2310 2309+1 := by
  rw [two_bad,example26.1,example26.2]
  decide

end
end Trail
