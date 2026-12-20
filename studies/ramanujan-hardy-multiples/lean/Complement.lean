import Blocks
namespace DigitsRH
noncomputable section
open Nat

variable {b k x y : ℕ}

theorem complement (hb : 1<b) {L : List ℕ} (p : Valid b L) :
    ∃ T : List ℕ, T.length=L.length ∧ Valid b T ∧
      ofDigits b L + ofDigits b T + 1 = b^L.length ∧
      ofDigits b L.reverse + ofDigits b T.reverse + 1 = b^L.length ∧
      L.sum + T.sum = L.length*(b-1) := by
  induction L with
  | nil => exact ⟨[],rfl,p,by simp⟩
  | cons x L ih =>
    have a := p x (by simp)
    obtain ⟨T,l,q,r,s,t⟩ := ih fun i h => p i (by simp [h])
    let u := b-1-x
    have e : x+u+1=b := by unfold u;omega
    refine ⟨u::T,by simp [l],?_,?_,?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · omega
      · exact q i h
    · simp only [ofDigits_cons,List.length_cons,pow_succ]
      nlinarith
    · rw [ofDigits_reverse_cons,ofDigits_reverse_cons,l,List.length_cons,pow_succ]
      nlinarith only [congrArg (fun z => b^L.length*z) e,s]
    · rw [List.sum_cons,List.sum_cons,List.length_cons,add_mul,one_mul];omega

theorem Block.comp (h : Block b k x y) (hb : 1<b) :
    Block b k (b^k-1-x) (b^k-1-y) ∧ S b x + S b (b^k-1-x) = k*(b-1) := by
  obtain ⟨L,rfl,p,rfl,rfl⟩ := h
  obtain ⟨T,l,q,r,s,t⟩ := complement hb p
  rw [show b^L.length-1-ofDigits b L = ofDigits b T by omega,
    show b^L.length-1-ofDigits b L.reverse = ofDigits b T.reverse by omega]
  refine ⟨⟨T,l,q,rfl,rfl⟩,?_⟩
  rw [S,S,sum_digits_ofDigits_eq_sum hb (l:=L.length) ⟨rfl,p⟩,
    sum_digits_ofDigits_eq_sum hb (l:=T.length) ⟨rfl,q⟩,t]

theorem S_complement (hb : 1<b) (h : x < b^k) :
    S b x + S b (b^k-1-x) = k*(b-1) := by
  obtain ⟨_,q⟩ := Block.exists_rev hb h
  exact (q.comp hb).2

theorem full (hb : 1<b) (k : ℕ) : Block b k (b^k-1) (b^k-1) ∧ S b (b^k-1)=k*(b-1) := by
  simpa [S] using (Block.zeros hb k).comp hb

theorem Block.extend (h : Block b k x y) (hb : 1<b) {j : ℕ} (hkj : k ≤ j) :
    Block b j x (b^(j-k)*y) := by
  have r := h.app (Block.zeros hb (j-k))
  rwa [Nat.add_sub_of_le hkj,mul_zero,add_zero,zero_add] at r

theorem unitSum (_hb : 1<b) {i : ℕ} (hi : i<b) : S b i=i := by
  by_cases e : i=0
  · simp [S,e]
  rw [S,digits_of_lt _ _ e hi];simp

theorem Block.unit (hb : 1<b) {j : ℕ} (h : j+1 ≤ k) :
    Block b k (b^j) (b^(k-(j+1))) := by
  have s := (Block.zeros hb j).app (Block.one hb)
  rw [zero_add,mul_one,mul_zero,add_zero] at s
  simpa using s.extend hb h

end
end DigitsRH
