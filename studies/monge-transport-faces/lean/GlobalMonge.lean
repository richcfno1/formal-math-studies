import Curvature

/-! The adjacent convention and the usual all-rectangle definition agree. -/
namespace Monge
open Finset

variable {n m : ℕ} {C : Grid n m}

theorem monge_iff_global : IsMonge C ↔
    ∀ i k j l, i < k → j < l → C i j + C k l ≤ C i l + C k j := by
  constructor
  · intro hc i k j l hik hjl
    have hi : i.val < k.val := hik
    have hj : j.val < l.val := hjl
    have he : encode (bend C) i j + encode (bend C) k l ≤
        encode (bend C) i l + encode (bend C) k j := by
      unfold encode
      rw [← sum_add_distrib, ← sum_add_distrib]
      apply sum_le_sum
      intro x _
      have hbox : box x i l + box x k j ≤ box x i j + box x k l := by
        unfold box
        split_ifs <;> first | omega | norm_num
      rw [← mul_add, ← mul_add]
      exact mul_le_mul_of_nonpos_left hbox (neg_nonpos.mpr (hc x))
    obtain ⟨u,v,h⟩ := sameCost_iff.mpr (show bend C = bend (encode (bend C)) from (bend_encode _).symm)
    linarith only [h i l, h k j, h i j, h k l, he]
  · intro h x
    have he := h x.1.castSucc x.1.succ x.2.castSucc x.2.succ
      (show x.1.val < x.1.val+1 from Nat.lt_succ_self _) (show x.2.val < x.2.val+1 from Nat.lt_succ_self _)
    unfold bend
    linarith

end Monge
