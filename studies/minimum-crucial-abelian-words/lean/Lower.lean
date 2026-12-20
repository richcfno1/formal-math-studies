import Words
namespace Minimum
open Finset
variable {n k : ℕ} {w : Word}

def label (i : Fin n) := i.val+1

theorem label_inj : Function.Injective (@label n) := by
  intro i j e
  unfold label at e
  exact Fin.ext (by omega)

theorem delta_sum (a : ℕ) : (∑ i : Fin n, tick a (label i)) ≤ 1 := by
  by_cases h : ∃ j : Fin n, a=label j
  · obtain ⟨j,rfl⟩ := h
    have g (i : Fin n) : tick (label j) (label i) = if i ∈ ({j} : Finset (Fin n)) then 1 else 0 := by
      simp [tick,label_inj.eq_iff,eq_comm]
    simp_rw [g]
    rw [pay,card_singleton]
  · have g (i : Fin n) : tick a (label i)=0 := by
      simp [tick,show a≠label i from fun e => h ⟨i,e⟩]
    simp [g]

theorem sum_labels (v : Word) : (∑ i : Fin n, v.count (label i)) ≤ v.length := by
  induction v with
  | nil => simp
  | cons a v ih =>
    simp only [List.count_cons,beq_iff_eq,List.length_cons,sum_add_distrib]
    exact Nat.add_le_add ih (delta_sum a)

def row (w : Word) (p : Fin n → ℕ) (i j : Fin n) := freq (label i :: w.reverse) 0 (p i) (label j)

theorem measure {p : Fin n → ℕ} (i j : Fin n) (c : Completion w k (label i) (p i))
    (t : ℕ) (ht : 0<t) (lt : t≤k) :
    freq w.reverse 0 (t*p i-1) (label j) + tick i j = t*row w p i j := by
  have g := (cumulative.mp c).2.2 t lt (label j)
  have pos := Nat.mul_pos ht c.1
  unfold row freq
  unfold freq at g
  simp only [List.drop_zero] at g ⊢
  conv at g =>
    lhs
    rw [← Nat.sub_add_cancel (show 1 ≤ t*p i by omega)]
  simpa only [List.take_succ_cons,List.count_cons,beq_iff_eq,label_inj.eq_iff,tick] using g

theorem lower_bound (hk : 4≤k) (hn : 100*k*k≤n)
    (h : ∀ x, 1≤x → x≤n → ∃ p i, i+k*p=w.length+1 ∧ Run (w++[x]) k i p) :
    Target k n ≤ w.length := by
  have hp (i : Fin n) : ∃ p, Completion w k (label i) p := by
    obtain ⟨p,g⟩ := h (label i) (by unfold label;omega) (by unfold label;omega)
    exact ⟨p,completion_forward.mpr g⟩
  choose p c using hp
  have np : 0<n := by nlinarith
  obtain ⟨N,_,g⟩ := exists_max_image univ p (show (univ : Finset (Fin n)).Nonempty from
    ⟨⟨0,np⟩,mem_univ _⟩)
  have total : (∑ i, row w p N i) ≤ p N := by
    simp only [row,freq,List.drop_zero]
    apply Nat.le_trans (sum_labels _)
    rw [List.length_take]
    omega
  have pos (i : Fin n) : 0<row w p i i := by
    have a := measure i i (c i) 1 (by decide) (by omega)
    simp [tick] at a
    omega
  have cmp (i j x : Fin n) (t s : ℕ) (pt : 0<t) (lt : t≤k) (ps : 0<s) (ls : s≤k)
      (leq : t*p i≤s*p j) :
      t*row w p i x+tick j x ≤ s*row w p j x+tick i x := by
    have a := measure i x (c i) t pt lt
    have b := measure j x (c j) s ps ls
    have d := freq_mono w.reverse (label x) (Nat.sub_le_sub_right leq 1)
    omega
  let P : Profile n k := ⟨hk,p,row w p,N,fun i => g i (mem_univ _),
    fun i => (c i).1,pos,total,cmp⟩
  have e : k*n ≤ p N+k+1 := P.bound hn
  have u := (c N).2.1
  simp at u
  have v := Nat.mul_le_mul_left k e
  have t := congrArg (k*k * ·) (show n-1+1=n by omega)
  have l : k*k*(n-1) ≤ w.length+k+1 := by linarith
  unfold Target
  omega
end Minimum
