import Endpoints

noncomputable section
namespace Beatty
open scoped Classical

variable {a r t : ℝ} {x y z : ℤ} {n p : ℕ}


variable {m s : ℕ}

def Shift (a : ℝ) (m s : ℕ) := ∀ i, coin a (i+s)=coin a i+m

theorem rational_shift (m : ℕ) (hs : 0<s) : Shift ((m:ℝ)/s) m s := by
  intro i
  have h : ((i:ℝ)+s)*((m:ℝ)/s)=(i:ℝ)*((m:ℝ)/s)+(m:ℤ) := by
    have : (s:ℝ)≠0 := by positivity
    push_cast
    field_simp

  rw [coin,Nat.cast_add,h,Int.floor_add_intCast,coin]

theorem forward_tail (h : Shift a m s) (k : ℕ) (hg : InTail a n x) :
    InTail a n (x+k*(m:ℤ)) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    obtain ⟨i,hi,he⟩ := ih
    exact ⟨i+s,by omega,by rw [h,← he];push_cast;ring⟩

theorem shift_up (h : Shift a m s) {l : List ℤ} (hg : ∀ z ∈ l, InTail a n z) :
    Small a (n+s) l.length (l.sum+l.length*(m:ℤ)) := by
  induction l with
  | nil => exact ⟨[],by simp,by simp,le_rfl⟩
  | cons x l ih =>
    rw [List.forall_mem_cons] at hg
    obtain ⟨i,hi,rfl⟩ := hg.1
    obtain ⟨L,hL,e,u⟩ := ih hg.2
    refine ⟨coin a (i+s)::L,List.forall_mem_cons.mpr ⟨⟨_,by omega,rfl⟩,hL⟩,?_,?_⟩
    · rw [List.sum_cons,e,h,List.sum_cons,List.length_cons];push_cast;ring
    simp [u]

theorem shift_down (h : Shift a m s) {l : List ℤ} (hg : ∀ z ∈ l, InTail a (n+s) z) :
    Small a n l.length (l.sum-l.length*(m:ℤ)) := by
  induction l with
  | nil => exact ⟨[],by simp,by simp,le_rfl⟩
  | cons x l ih =>
    rw [List.forall_mem_cons] at hg
    obtain ⟨i,hi,rfl⟩ := hg.1
    obtain ⟨L,hL,e,u⟩ := ih hg.2
    have he : coin a i=coin a (i-s)+m := by rw [← h,Nat.sub_add_cancel (by omega)]
    refine ⟨coin a (i-s)::L,List.forall_mem_cons.mpr ⟨⟨_,by omega,rfl⟩,hL⟩,?_,?_⟩
    · rw [List.sum_cons,e,List.sum_cons,he,List.length_cons];push_cast;ring
    simp [u]

theorem add_multiple (h : Shift a m s) (hg : Small a n p x) (hx : 0<x) (k : ℕ) :
    Can a n (x+k*(m:ℤ)) := by
  obtain ⟨l,hl,rfl,_⟩ := hg
  cases l with
  | nil => simp at hx
  | cons y l =>
    rw [List.forall_mem_cons] at hl
    exact ⟨(y+k*(m:ℤ))::l,List.forall_mem_cons.mpr ⟨forward_tail h k hl.1,hl.2⟩,
      by rw [List.sum_cons,List.sum_cons];ring⟩

theorem backward_tail (ha : 1≤a) (h : Shift a m s) (k : ℕ) (hg : InTail a n x)
    (hx : coin a n+k*(m:ℤ)≤x) : InTail a n (x-k*(m:ℤ)) := by
  have ht (j : ℕ) (i : ℕ) : coin a (j+i*s)=coin a j+i*(m:ℤ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,h,ih];push_cast;ring
  rcases hx.eq_or_lt with hh|hh
  · exact ⟨n,le_rfl,by omega⟩
  obtain ⟨i,hi,rfl⟩ := hg
  have hj : n+k*s< i := by
    by_contra! hu
    have h' := InTail.lower ha (show InTail a i (coin a (n+k*s)) from ⟨_,hu,rfl⟩)
    rw [ht] at h'
    omega
  have he := ht (i-k*s) k
  rw [Nat.sub_add_cancel (by omega)] at he
  exact ⟨i-k*s,by omega,by omega⟩

theorem sub_multiple (ha : 1≤a) (h : Shift a m s) (k : ℕ) (hg : Small a n p x)
    (hx : p*(coin a n+k*(m:ℤ))<x) : Can a n (x-k*(m:ℤ)) := by
  obtain ⟨l,hl,rfl,hj⟩ := hg
  have hc : 0≤coin a n+k*(m:ℤ) := by
    have h1 := coin_ge ha n
    have h2 : 0≤k*(m:ℤ) := by positivity
    omega
  have ht : (l.length:ℤ)*(coin a n+k*(m:ℤ))<l.sum :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hc) hx
  clear hj hx
  induction l with
  | nil => simp at ht
  | cons y l ih =>
    rw [List.forall_mem_cons] at hl
    by_cases he : coin a n+k*(m:ℤ)≤y
    · exact ⟨(y-k*(m:ℤ))::l,List.forall_mem_cons.mpr
        ⟨backward_tail ha h k hl.1 he,hl.2⟩,by rw [List.sum_cons,List.sum_cons];ring⟩
    rw [List.sum_cons,List.length_cons] at ht
    push_cast at ht
    obtain ⟨L,hL,he⟩ := ih hl.2 (by linarith)
    exact ⟨y::L,List.forall_mem_cons.mpr ⟨hl.1,hL⟩,by rw [List.sum_cons,he,List.sum_cons];ring⟩

end Beatty
