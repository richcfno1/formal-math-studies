import Fibres
import Obstruction

/-!
# The two-moment threshold at plastic entropy

The return mean alone leaves an entire binary shift in a fibre.
Adding the second return moment separates every normalized mask.
The coding has explicit two-sided metric bounds.
-/

noncomputable section
namespace Renewal

def variance (q : ℝ) (a : Mask) : ℝ := moment q a 2 - (moment q a 1)^2

variable {q : ℝ} {a b : Mask} {n : ℕ}

theorem encode_index (hf : FirstDiff a b n) : FirstDiff (encode a) (encode b) (15*n+1) := by
  constructor
  · intro i hi
    by_cases hlt : i < 15*n
    · rw [encode,encode,hf.1 (i/15) (by omega)]
    have he : i = 15*n := by omega
    rw [he,encode,encode,Nat.mul_mod_right]
    cases a (15*n/15) <;> cases b (15*n/15) <;> rfl
  rw [encode_read,encode_read]
  exact hf.2

theorem variance_metric (h : Plastic q) (hf : FirstDiff a b n) :
    q^(15*n+1) / 100000 < |variance q (encode a) - variance q (encode b)| ∧
    |variance q (encode a) - variance q (encode b)| ≤ 902/10 * q^(15*n+1) := by
  rw [variance,variance,encode_mean h a b,sub_sub_sub_cancel_right]
  exact fixed_mean h (encode_normal h _) (encode_normal h _) (encode_index hf) (encode_mean h _ _)

theorem variance_identifies (h : Plastic q) (ha : Normal q a) (hb : Normal q b)
    (hm : moment q a 1 = moment q b 1) (hv : variance q a = variance q b) : a = b := by
  rw [variance,variance,hm] at hv
  exact identify h ha hb hm (by linarith only [hv])

theorem no_one_moment (h : Plastic q) :
    ∃ a b, Normal q a ∧ Normal q b ∧ moment q a 1 = moment q b 1 ∧ a ≠ b := by
  refine ⟨encode full, encode blank, encode_normal h _, encode_normal h _, encode_mean h _ _, ?_⟩
  intro he
  have htf : true = false := congrFun (encode_injective he) 0
  contradiction

end Renewal
