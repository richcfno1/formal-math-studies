import Fried

open Finset
namespace Fried

variable {n m i j : ℕ} {a b : Vec}

noncomputable def shift (a : Vec) (i j : ℕ) := bump (lower a i) j

def crossing (n : ℕ) (a b : Vec) (i j : ℕ) :=
  i<j ∧ j≤n ∧ b i<a i ∧ a j<b j ∧
    ∀ k, i≤k → k<j → pre b (k+1)<pre a (k+1)

theorem find_crossing (ha : shape n m a) (hb : shape n m b)
    (h : ∃ t, t≤n ∧ pre b (t+1)<pre a (t+1)) : ∃ i j, crossing n a b i j := by
  let i := Nat.find h
  have hi : i≤n ∧ pre b (i+1)<pre a (i+1) := Nat.find_spec h
  have hp : pre a i ≤ pre b i := by
    by_cases h0 : i=0
    · rw [h0]; simp [pre]
    have hh := Nat.find_min h (show i-1 < i by omega)
    rw [Nat.sub_add_cancel (by omega)] at hh
    omega
  have hin : i<n := by
    by_contra! hc
    rw [show i=n by omega,ha.2,hb.2] at hi
    omega
  have hx : ∃ j, i<j ∧ pre a (j+1)≤pre b (j+1) :=
    ⟨n,hin,by rw [ha.2,hb.2]⟩
  let j := Nat.find hx
  obtain ⟨hij,hle⟩ : i<j ∧ pre a (j+1)≤pre b (j+1) := Nat.find_spec hx
  have hjn : j≤n := Nat.find_min' hx ⟨hin,by rw [ha.2,hb.2]⟩
  have hq : ∀ k, i≤k → k<j → pre b (k+1)<pre a (k+1) := by
    intro k hl hu
    by_cases he : k=i
    · rw [he]; exact hi.2
    have := Nat.find_min hx hu
    omega
  have hh := hq (j-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hh
  rw [pre_step,pre_step] at hi hle
  exact ⟨i,j,hij,hjn,by omega,by omega,hq⟩

theorem any_crossing (ha : shape n m a) (hb : shape n m b) (hd : a ≠ b) :
    (∃ i j, crossing n a b i j) ∨ (∃ i j, crossing n b a i j) := by
  by_cases h : ∃ t, t≤n ∧ pre b (t+1)<pre a (t+1)
  · exact Or.inl (find_crossing ha hb h)
  by_cases h' : ∃ t, t≤n ∧ pre a (t+1)<pre b (t+1)
  · exact Or.inr (find_crossing hb ha h')
  push Not at h h'
  have he (i : ℕ) (hi : i≤n) : pre a (i+1)=pre b (i+1) :=
    le_antisymm (h i hi) (h' i hi)
  apply False.elim
  apply hd
  apply Finsupp.ext
  intro i
  by_cases hi : i≤n
  · have hh : pre a i=pre b i := by
      cases i with
      | zero => simp [pre]
      | succ i => exact he i (by omega)
    have hk := he i hi
    rw [pre_step,pre_step,hh] at hk
    omega
  rw [ha.1 _ (by omega),hb.1 _ (by omega)]

theorem shift_shape (ha : shape n m a) (hi : i≤n) (hj : j≤n) (hp : a i ≠ 0) :
    shape n m (shift a i j) := by
  have hf := pre_bump (lower a i) i (n+1)
  rw [restore hp,ha.2,ite_eq_left (by omega)] at hf
  constructor
  · intro k hk
    simp [shift,bumped,lowered,ha.1 k hk,show k ≠ j by omega]
  · rw [shift,pre_bump,ite_eq_left (by omega)]
    omega

theorem shift_ne (hp : a i ≠ 0) (hij : i ≠ j) : shift a i j ≠ a := by
  intro he
  have hh := congrArg (fun x : Vec => x i) he
  simp [shift,bumped,lowered,hij] at hh
  omega

theorem pre_shift (hp : a i ≠ 0) (k : ℕ) :
    pre (shift a i j) k + (if i<k then 1 else 0) = pre a k + (if j<k then 1 else 0) := by
  have hh := pre_bump (lower a i) i k
  rw [restore hp] at hh
  rw [shift,pre_bump]
  omega

theorem cost_shift (hi : i ≤ n) (hj : j ≤ n) (hp : a i ≠ 0) (he : i ≠ j) :
    cost n a = a i * cost n (lower a i) ∧
    cost n (shift a i j) = (a j+1) * cost n (lower a i) := by
  have hh := cost_bump (lower a i) hi
  rw [restore hp,lowered,ite_eq_left rfl,Nat.sub_add_cancel (by omega)] at hh
  exact ⟨hh,by rw [shift,cost_bump _ hj,lowered,ite_eq_right (Ne.symm he),Nat.sub_zero]⟩

theorem shift_cost (h : crossing n a b i j) :
    cost n (shift a i j) * cost n (shift b j i) ≤ cost n a * cost n b := by
  obtain ⟨hij,hjn,hi,hj,_⟩ := h
  obtain ⟨ha,ha'⟩ := cost_shift (hij.le.trans hjn) hjn (by omega : a i ≠ 0) hij.ne
  obtain ⟨hb,hb'⟩ := cost_shift hjn (hij.le.trans hjn) (by omega : b j ≠ 0) (Ne.symm hij.ne)
  rw [ha,ha',hb,hb']
  nlinarith only [Nat.mul_le_mul_right (cost n (lower a i)*cost n (lower b j))
    (Nat.mul_le_mul hi hj)]

theorem shift_mass (h : crossing n a b i j) :
    mass n a * mass n b ≤ mass n (shift a i j) * mass n (shift b j i) := by
  obtain ⟨hij,hjn,hi,hj,hp⟩ := h
  unfold mass
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod
  intro k _
  have ha := pre_shift (j:=j) (by omega : a i ≠ 0) (k+1)
  have hb := pre_shift (j:=i) (by omega : b j ≠ 0) (k+1)
  by_cases hm : i≤k ∧ k<j
  · have hh := hp k hm.1 hm.2
    rw [ite_eq_left (by omega),ite_eq_right (by omega)] at ha
    rw [ite_eq_right (by omega),ite_eq_left (by omega)] at hb
    by_cases hz : slot b k=0
    · simp [hz]
    have hx : slot (shift a i j) k+1=slot a k := by unfold slot at *;omega
    have hy : slot (shift b j i) k=slot b k+1 := by unfold slot at *;omega
    have hl : slot b k ≤ slot (shift a i j) k := by unfold slot;omega
    rw [← hx,hy]
    nlinarith
  have he : slot (shift a i j) k=slot a k := by unfold slot;split_ifs at * <;> omega
  have he' : slot (shift b j i) k=slot b k := by unfold slot;split_ifs at * <;> omega
  rw [he,he']

end Fried
