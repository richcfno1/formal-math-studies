import Address
import Layers

namespace Slow

variable {x y bs : List Nat} {k d a s : Nat}

theorem sweep_spec (t : Nat) (h : Below x (caps bs)) (ha : a<s) :
    (sweep t bs s k).testBit (a+s*address bs x) ↔
      ∃ y, Step k x y ∧ t.testBit (a+s*address bs y) := by
  induction bs generalizing x s a k with
  | nil =>
    rw [sweep,address,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨l,g⟩
      have u : k≤x.sum := by
        by_contra e
        exact (Nat.not_le.mpr (scaled ha (Nat.lt_of_not_le e))) l
      obtain ⟨y,q⟩ := binary (n:=4) h u
      rw [← q.spend,Nat.mul_add] at g
      exact ⟨y,q,by rw [address]; rwa [← Nat.add_assoc,Nat.add_sub_cancel] at g⟩
    · rintro ⟨y,q,g⟩
      rw [← q.spend,Nat.mul_add,← Nat.add_assoc,Nat.add_sub_cancel]
      exact ⟨by omega,g⟩
  | cons b bs ih =>
    cases h with
    | @cons v _ xs _ f g =>
      cases k with
      | zero =>
        rw [sweep]
        exact ⟨fun h => ⟨_,Step.ident _,h⟩,fun ⟨y,q,t⟩ => q.zero ▸ t⟩
      | succ k =>
        have hv := scaled ha (Nat.lt_succ_of_le f)
        rw [address,Nat.mul_add,← Nat.mul_assoc,← Nat.add_assoc,sweep,
          Nat.testBit_or,Bool.or_eq_true,ih g hv,take_iff _ f ha (address_lt g)]
        constructor
        · rintro (⟨y,q,u⟩|⟨l,u⟩)
          · refine ⟨_,.skip v q,?_⟩
            rw [address,Nat.mul_add,← Nat.mul_assoc,← Nat.add_assoc]
            exact u
          · have h1 := scaled ha (show v-1<b+1 by omega)
            obtain ⟨y,q,p⟩ := (ih g h1).mp u
            refine ⟨(v-1)::y,?_,?_⟩
            · exact (show v-1+1=v by omega) ▸ Step.take (v-1) q
            · rw [address,Nat.mul_add,← Nat.mul_assoc,← Nat.add_assoc]
              exact p
        · rintro ⟨y,q,u⟩
          cases q with
          | skip _ q =>
            rw [address,Nat.mul_add,← Nat.mul_assoc,← Nat.add_assoc] at u
            exact Or.inl ⟨_,q,u⟩
          | take v q =>
            rw [address,Nat.mul_add,← Nat.mul_assoc,← Nat.add_assoc] at u
            exact Or.inr ⟨Nat.succ_pos _, (ih g (scaled ha (by exact Nat.lt_succ_of_le (Nat.le_of_succ_le f)))).mpr ⟨_,q,u⟩⟩

theorem iteration_spec (h : Below x (caps bs)) :
    (iteration bs d).testBit (address bs x) ↔ layer 4 d x := by
  induction d generalizing x with
  | zero => rw [iteration,fill_iff,layer];exact iff_true_intro (address_lt h)
  | succ d ih =>
    have f := sweep_spec (k:=4) (iteration bs d) h (by decide : 0<1)
    simp only [Nat.one_mul,Nat.zero_add] at f
    rw [iteration,Nat.testBit_xor,Nat.testBit_and,layer]
    have u := fill_iff.mpr (address_lt h)
    rw [u]
    simp only [Bool.and_true,Bool.true_xor,Bool.not_eq_true',← Bool.not_eq_true]
    rw [f]
    constructor
    · rintro g y ⟨_,q⟩ r
      exact g ⟨_,q,(ih (downward h q)).mpr r⟩
    · rintro g ⟨y,q,r⟩
      exact g y ⟨by decide,q⟩ ((ih (downward h q)).mp r)

end Slow
