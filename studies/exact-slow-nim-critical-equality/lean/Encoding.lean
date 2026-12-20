import Delay
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Critical
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

abbrev H := Pos 14
abbrev D := Pick 14
def part (X : H) (S : D) := ∑ i∈S, (16:ℕ)^X i
def code (X : H) := part X univ
def level (X : H) (a : ℕ) := univ.filter fun i => X i=a
def lows (X : H) (a : ℕ) := univ.filter fun i => X i<a
def freq (z a : ℕ) := z / 16^a % 16
def low (z a : ℕ) := (z % 16^a)%15
def trim (X : H) (a : ℕ) : H := fun i => min (X i) a
def crop (z a : ℕ) := z%16^a + 16^a*(14-low z a)
def target (z u : ℕ) := (16*z-15*u)/16

variable {X : H} {S : D} {a : ℕ}

theorem small (S : D) : S.card≤14 := by
  simpa using card_le_card (subset_univ S)
theorem parts (X : H) (S : D) : part X S % 15 = S.card := by
  induction S using Finset.induction_on with
  | empty => simp [part]
  | @insert i S e ih =>
    have t := small (insert i S)
    rw [card_insert_of_notMem e] at t ⊢
    have u (a : ℕ) : (16:ℕ)^a%15=1 := by
      induction a with
      | zero => rfl
      | succ a ih => rw [pow_succ,Nat.mul_mod,ih]
    rw [show part X (insert i S)=16^X i + part X S by simp [part,e],
      Nat.add_mod,u,ih]
    omega

theorem fields (X : H) (a : ℕ) (S : D) :
    ∃ h : ℕ, part X S = part X (S.filter fun i => X i<a) +
      16^a * ((S.filter fun i => X i=a).card + 16*h) ∧
      part X (S.filter fun i => X i<a)*16 ≤ S.card*16^a := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [part]⟩
  | @insert i S e ih =>
    obtain ⟨h,f,t⟩ := ih
    rw [show part X (insert i S)=16^X i + part X S by simp [part,e],f,
      card_insert_of_notMem e,add_mul,one_mul]
    rcases lt_trichotomy (X i) a with l|l|l
    · have k : i∉S.filter fun j => X j<a := fun r => e (mem_filter.mp r).1
      refine ⟨h,?_⟩
      rw [filter_insert,filter_insert,ite_eq_left l,ite_eq_right l.ne]
      rw [show part X (insert i (S.filter fun j => X j<a)) =
         16^X i + part X (S.filter fun j => X j<a) by rw [part,part,sum_insert k]]
      refine ⟨by ring,?_⟩
      rw [add_comm,add_mul,← pow_succ]
      exact Nat.add_le_add t (Nat.pow_le_pow_right (by decide) l)
    · have k : i∉S.filter fun j => X j=a := fun r => e (mem_filter.mp r).1
      refine ⟨h,?_⟩
      rw [filter_insert,filter_insert,ite_eq_right (not_lt_of_ge l.ge),
        ite_eq_left l,card_insert_of_notMem k]
      exact ⟨by rw [l]; ring,t.trans (Nat.le_add_right _ _)⟩
    · refine ⟨h+16^(X i-(a+1)),?_⟩
      rw [filter_insert,filter_insert,ite_eq_right (not_lt_of_ge l.le),ite_eq_right l.ne']
      refine ⟨?_,t.trans (Nat.le_add_right _ _)⟩
      have u : 16^(X i)=(16:ℕ)^(a+1)*16^(X i-(a+1)) := by
        rw [← pow_add,Nat.add_sub_of_le l]
      rw [u,pow_succ]
      ring

theorem read_fields (X : H) (a : ℕ) :
    code X % 16^a = part X (lows X a) ∧ freq (code X) a = (level X a).card := by
  obtain ⟨h,f,t⟩ := fields X a univ
  change code X = part X (lows X a) + 16^a*((level X a).card + 16*h) at f
  have p : 0 < (16:ℕ)^a := Nat.pow_pos (by decide)
  rw [card_fin] at t
  have u : part X (lows X a) < 16^a := by unfold lows; omega
  have b := small (level X a)
  rw [freq,f,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u,
    Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt u,zero_add,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (show (level X a).card<16 by omega)]
  exact ⟨rfl,rfl⟩

theorem read_low (X : H) (a : ℕ) : low (code X) a=(lows X a).card := by
  rw [low,(read_fields X a).1,parts]
theorem crop_code (X : H) (a : ℕ) : crop (code X) a = code (trim X a) := by
  rw [crop,(read_fields X a).1,read_low,code,part,part,← sum_filter_add_sum_filter_not univ
    (fun i => X i<a)]
  congr 1
  · apply sum_congr rfl
    intro i m
    rw [trim,min_eq_left (mem_filter.mp m).2.le]
  rw [show (∑ i∈univ.filter (fun i => ¬X i<a), (16:ℕ)^(trim X a i)) =
    ∑ _i∈univ.filter (fun i => ¬X i<a), (16:ℕ)^a by
      apply sum_congr rfl
      intro i m
      rw [trim,min_eq_right (not_lt.mp (mem_filter.mp m).2)]]
  have h := card_filter_add_card_filter_not (s:=(univ : D)) (fun i => X i<a)
  rw [card_fin] at h
  rw [sum_const,Nat.nsmul_eq_mul,mul_comm]
  unfold lows
  congr 1
  omega

theorem target_code (h : ∀ i∈S, 0<X i) : target (code X) (part X S) = code (after X S) := by
  have t : 16 * code (after X S)+15*part X S=16*code X := by
    unfold code part
    have u : (∑ i∈S,16^X i) = ∑ i, if i∈S then 16^X i else (0:ℕ) := by
      rw [← sum_filter]
      simp
    rw [u,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases e : i∈S
    · simp only [after,e,ite_true]
      have z : (16:ℕ)^X i=16^(X i-1)*16 := by
        rw [← pow_succ,Nat.sub_add_cancel (h i e)]
      rw [z]
      ring
    simp [after,e]
  unfold target
  omega

theorem one_level (h : ∀ i∈S, X i=a) : part X S = S.card * 16^a := by
  unfold part
  rw [show (∑ i∈S, (16:ℕ)^X i)=∑ _i∈S, (16:ℕ)^a by
    apply sum_congr rfl
    intro i m
    rw [h i m],sum_const,Nat.nsmul_eq_mul]

end
end Critical
