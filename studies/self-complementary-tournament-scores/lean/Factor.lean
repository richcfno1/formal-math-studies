import Counts
namespace Score
noncomputable section
open Finset

theorem factor (n : ℕ) : conv (count Low) (count Good) n = B n := by
  let f : (Σ j : Fin (n+1), Slice Low j × Slice Good (n-j)) → Slice AnyWalk n :=
    fun ⟨j,x,y⟩ => ⟨x.1++y.1,by
      rw [List.length_append,x.2.1,y.2.1]; omega, x.2.2.1.add y.2.2.1,trivial⟩
  have h : Function.Bijective f := by
    constructor
    · rintro ⟨i,x,y⟩ ⟨j,u,v⟩ e
      obtain ⟨p,q⟩ := split_unique x.2.2.1 x.2.2.2 y.2.2.2 u.2.2.1 u.2.2.2 v.2.2.2
        (show x.1++y.1 = u.1++v.1 from congrArg Subtype.val e)
      have eq : i = j := by
        apply Fin.ext
        have := x.2.1
        have := u.2.1
        have := congrArg List.length p
        omega
      subst j
      rw [show x = u from Subtype.ext p,show y=v from Subtype.ext q]
    · rintro ⟨w,p,b,_⟩
      obtain ⟨x,y,bx,lx,by',gy,rfl⟩ := split_low b
      rw [List.length_append,bx.len,by'.len] at p
      refine ⟨⟨⟨dn x,by omega⟩,⟨x,bx.len,bx,lx⟩,⟨y,?_,by',gy⟩⟩,rfl⟩
      simp only [by'.len];omega
  have a := Nat.card_congr (Equiv.ofBijective f h)
  rw [card_pairs] at a
  exact a.trans (any_count n)

theorem low_le (n : ℕ) : count Low n ≤ count Good n := by
  let f : Slice Low n → Slice Good n := fun x =>
    ⟨x.1.reverse,by rw [List.length_reverse,x.2.1],by simpa [Bal] using x.2.2.1,
      x.2.2.2.good_rev⟩
  exact Nat.card_le_card_of_injective f fun x y h =>
    Subtype.ext (List.reverse_injective (show x.1.reverse = y.1.reverse from congrArg Subtype.val h))

theorem good_le (n : ℕ) : count Good n ≤ count Low (n+2) := by
  let f : Slice Good n → Slice Low (n+2) := fun x =>
    ⟨(wrap x.1).reverse,by simp [wrap,x.2.1];omega,
      by simpa only [Bal,rev_ht] using wrap_bal x.2.2.1,wrap_low x.2.2.1 x.2.2.2⟩
  exact Nat.card_le_card_of_injective f fun x y h =>
    Subtype.ext (wrap_inj (List.reverse_injective (show (wrap x.1).reverse =
      (wrap y.1).reverse from congrArg Subtype.val h)))

theorem sandwich (n : ℕ) :
    B n ≤ conv (count Good) (count Good) n ∧ conv (count Good) (count Good) n ≤ B (n+2) := by
  rw [← factor,← factor]
  unfold conv
  constructor
  · exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (low_le i)
  · let f := fun i => count Low i * count Good (n+2-i)
    calc
      _ ≤ ∑ i ∈ range (n+1), f (i+2) := by
        apply sum_le_sum
        intro i _
        unfold f
        rw [show n+2-(i+2)=n-i by omega]
        exact Nat.mul_le_mul_right _ (good_le i)
      _ ≤ ∑ i ∈ range (n+2+1), f i := by
        rw [show n+2+1=n+1+1+1 by omega,sum_range_succ' f (n+1+1),sum_range_succ' (fun k => f (k+1)) (n+1)]
        exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

end
end Score
