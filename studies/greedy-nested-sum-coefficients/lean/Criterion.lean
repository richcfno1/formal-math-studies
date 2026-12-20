import Local

open Finset
namespace Fried

variable {n m i j : ℕ} {a b : Vec}

theorem shift_exchange (ha : shape n m a) (hb : shape n m b) (h : crossing n a b i j) :
    C n m a * C n m b ≤ C n m (shift a i j) * C n m (shift b j i) := by
  have hc := shift_cost h
  have hm := shift_mass h
  obtain ⟨hij,hjn,hi,hj,_⟩ := h
  have ha' := shift_shape ha (hij.le.trans hjn) hjn (by omega : a i ≠ 0)
  have hb' := shift_shape hb hjn (hij.le.trans hjn) (by omega : b j ≠ 0)
  have ht : (C n m a * cost n a) * (C n m b * cost n b) ≤
      (C n m (shift a i j) * cost n (shift a i j)) *
      (C n m (shift b j i) * cost n (shift b j i)) := by
    rw [formula _ _ _ ha,formula _ _ _ hb,formula _ _ _ ha',formula _ _ _ hb']
    nlinarith only [Nat.mul_le_mul_left (m.factorial*m.factorial) hm]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (cost_pos n (shift a i j)) (cost_pos n (shift b j i)))
  nlinarith only [ht,Nat.mul_le_mul_left (C n m a*C n m b) hc]

def gap (n : ℕ) (a b : Vec) := ∑ i ∈ range (n+1), (b i-a i)

theorem closer (hj : j ≤ n) (hi' : b i < a i) (hj' : a j < b j) :
    gap n a (shift b j i) < gap n a b := by
  have he : i ≠ j := by intro h; subst j; omega
  apply sum_lt_sum
  · intro k _
    rw [shift,bumped,lowered]
    split_ifs <;> (subst_vars;omega)
  exact ⟨j,mem_range.mpr (by omega),by rw [shift,bumped,lowered,ite_eq_left rfl,ite_eq_right (Ne.symm he)];omega⟩

theorem direction (ha : shape n m a) (hb : shape n m b) (hd : a ≠ b) :
    ∃ i j, i ≤ n ∧ j ≤ n ∧ b i<a i ∧ a j<b j ∧
    C n m a * C n m b ≤ C n m (shift a i j) * C n m (shift b j i) := by
  rcases any_crossing ha hb hd with ⟨i,j,h⟩|⟨j,i,h⟩
  · exact ⟨i,j,h.1.le.trans h.2.1,h.2.1,h.2.2.1,h.2.2.2.1,shift_exchange ha hb h⟩
  · refine ⟨i,j,h.2.1,h.1.le.trans h.2.1,h.2.2.2.1,h.2.2.1,?_⟩
    rw [mul_comm,mul_comm (C n m (shift a i j))]
    exact shift_exchange hb ha h

def stable (n m : ℕ) (a : Vec) :=
  ∀ i j, i≤n → j≤n → i≠j → a i≠0 → C n m (shift a i j) ≤ C n m a

theorem local_global (ha : feasible n m a) : best n m a ↔ stable n m a := by
  refine ⟨fun h _ _ _ _ _ _ => h _,?_⟩
  intro h b
  generalize hx : gap n a b=t
  induction t using Nat.strong_induction_on generalizing b with
  | ind t ih =>
    by_cases hd : a=b
    · rw [hd]
    by_cases hp : 0 < C n m b
    · obtain ⟨i,j,hi,hj,hi',hj',he⟩ := direction ha.1 (support n m b hp) hd
      have hij : i≠j := by intro hc;subst j;omega
      have hs := h i j hi hj hij (by omega)
      have hl := ih _ (hx ▸ closer hj hi' hj') (shift b j i) rfl
      exact Nat.le_of_mul_le_mul_left (he.trans (Nat.mul_le_mul hs hl))
        ((positive_iff ..).mpr ha)
    omega

theorem tie_iff (ha : best n m a) :
    (∃ b, b≠a ∧ best n m b) ↔
    ∃ i j, i≤n ∧ j≤n ∧ i≠j ∧ a i≠0 ∧ C n m (shift a i j)=C n m a := by
  constructor
  · rintro ⟨b,hne,hb⟩
    have hf := best_feasible ha
    obtain ⟨i,j,hi,hj,hi',hj',he⟩ := direction hf.1 (best_feasible hb).1 (Ne.symm hne)
    have hij : i≠j := by intro hc;subst j;omega
    refine ⟨i,j,hi,hj,hij,by omega,le_antisymm (ha _) ?_⟩
    exact Nat.le_of_mul_le_mul_right (he.trans (Nat.mul_le_mul_left _ (hb _)))
      ((positive_iff ..).mpr (best_feasible hb))
  · rintro ⟨i,j,_,_,hij,hp,he⟩
    exact ⟨_,shift_ne hp hij,fun b => (ha b).trans_eq he.symm⟩

theorem comparison (ha : shape n m a) (hi : i≤n) (hj : j≤n) (hij : i≠j) (hp : a i≠0) :
    C n m (shift a i j) ≤ C n m a ↔
    mass n (shift a i j) * a i ≤ mass n a * (a j+1) := by
  obtain ⟨h₁,h₂⟩ := cost_shift hi hj hp hij
  have h₃ := formula _ _ _ (shift_shape ha hi hj hp)
  have h₄ := formula _ _ _ ha
  rw [h₁] at h₄
  rw [h₂] at h₃
  have hx : 0 < a i * (a j+1) * cost n (lower a i) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (cost_pos ..)
  constructor
  · intro h
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos m)
    nlinarith only [Nat.mul_le_mul_right (a i*(a j+1)*cost n (lower a i)) h,
      congrArg (·*a i) h₃,congrArg (·*(a j+1)) h₄]
  · intro h
    apply Nat.le_of_mul_le_mul_right _ hx
    nlinarith only [Nat.mul_le_mul_left m.factorial h,
      congrArg (·*a i) h₃,congrArg (·*(a j+1)) h₄]

end Fried
