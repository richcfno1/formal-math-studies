import Blocks
namespace DigitsRH
noncomputable section
open Nat

variable {b k j z n w x y : ℕ}

def Segment (b k z n w : ℕ) : Prop :=
  ∃ j u v : ℕ, j+k ≤ w ∧ v<b^j ∧ n=v+b^j*(z+b^k*u)

theorem Segment.zero (h : k≤w) (hb : 1<b) : Segment b k z z w :=
  ⟨0,0,0,by omega,by positivity,by simp⟩

theorem join_lt (hx : x < b^j) (hy : y<b^k) : x+b^j*y < b^(j+k) := by
  rw [pow_add]
  exact lt_of_lt_of_le (show x+b^j*y<b^j*(y+1) by rw [mul_add,mul_one]; omega)
    (Nat.mul_le_mul_left _ hy)

theorem Segment.low (h : Segment b k z n w) (hx : x < b^j) :
    Segment b k z (x+b^j*n) (j+w) := by
  obtain ⟨l,u,v,a,c,rfl⟩ := h
  refine ⟨j+l,u,x+b^j*v,by omega,join_lt hx c,?_⟩
  rw [pow_add];ring

theorem Segment.high (h : Segment b k z n w) (x j : ℕ) :
    Segment b k z (n+b^w*x) (w+j) := by
  obtain ⟨l,u,v,a,c,rfl⟩ := h
  refine ⟨l,u+b^(w-(l+k))*x,v,by omega,c,?_⟩
  have e : b^w=b^l*b^k*b^(w-(l+k)) := by rw [←pow_add,←pow_add,Nat.add_sub_of_le a]
  rw [e]; ring

theorem Segment.finish (h : Segment b k z n w) (hb : 1<b) (hx : 0<x) :
    Has b k z (n+b^w*x) := by
  obtain ⟨l,u,v,a,c,rfl⟩ := h
  refine ⟨l,u+b^(w-(l+k))*x,v,by positivity,c,?_⟩
  have e : b^w=b^l*b^k*b^(w-(l+k)) := by rw [←pow_add,←pow_add,Nat.add_sub_of_le a]
  rw [e];ring

theorem Has.high (h : Has b k z n) (hb : 1<b) (hn : n < b^w) (x : ℕ) :
    Has b k z (n+b^w*x) := by
  obtain ⟨l,u,v,a,c,rfl⟩ := h
  have f : b^(l+k) ≤ v+b^l*(z+b^k*u) := by
    rw [pow_add]
    exact le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.le_mul_of_pos_right _ a)
      (Nat.le_add_left _ z))) (Nat.le_add_left _ v)
  have d : l+k ≤ w := le_of_not_gt fun t =>
    hn.not_ge ((Nat.pow_le_pow_right (by omega : 0<b) t.le).trans f)
  refine ⟨l,u+b^(w-(l+k))*x,v,by positivity,c,?_⟩
  have e : b^w=b^l*b^k*b^(w-(l+k)) := by rw [←pow_add,←pow_add,Nat.add_sub_of_le d]
  rw [e];ring

theorem Has.shift (h : Has b k z n) (hb : 1<b) (j : ℕ) : Has b k z (b^j*n) := by
  obtain ⟨l,u,v,a,c,rfl⟩ := h
  refine ⟨j+l,u,b^j*v,a,by rw [pow_add];gcongr,?_⟩
  rw [pow_add];ring

theorem Has.word (h : Has b k z n) (hb : 1<b) {L : List ℕ} (p : Valid b L)
    (l : L.length=k) (e : ofDigits b L=z) :
    ∃ A B : List ℕ, digits b n = A ++ L ++ B := by
  obtain ⟨j,u,v,a,c,rfl⟩ := h
  have r : z < b^k := e ▸ l ▸ ofDigits_lt_base_pow_length hb p
  have eq : digitsAppend b k z = L :=
    ofDigits_inj_of_len_eq hb ((length_digitsAppend hb _ r).trans l.symm) (padded hb _ _) p
      ((pad_value _ _ _).trans e.symm)
  exact ⟨digitsAppend b j v,digits b u,by
    rw [pad_digits hb c (by positivity),pad_digits hb r a,eq,List.append_assoc]⟩

end
end DigitsRH
