import Account

namespace Harmonic.Mark

open SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {R : Rooted G}
variable (M : Mark R)

noncomputable def token (x : V) : ℕ := if M.a x then (if M.b x then 2 else 3) else 1

noncomputable def volume (x : V) := ∑ y ∈ R.kids x, M.token y

noncomputable def flag (x : V) : ℕ := if ¬M.a x ∧ 2 ≤ G.degree x then 1 else 0

noncomputable def flags := ∑ x ∈ R.tail, M.flag x

theorem flagsBound : 4*(M.flags:ℚ) ≤ M.bank := by
  unfold flags bank
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x e
  have n : x ≠ R.root := (Finset.mem_erase.mp e).1
  unfold flag
  split
  · rename_i t
    simpa using (M.noMark n t.1 t.2).1
  simpa using (M.nonneg n).1

theorem tokenBound (x : V) : M.token x ≤ 3 := by unfold token; split_ifs <;> decide

theorem localSize {x : V} (n : x ≠ R.root) (d : G.degree x ≤ 2) :
    M.volume x+1 ≤ M.token x+3*M.flag x := by
  have l := R.count n
  by_cases p : 2 ≤ G.degree x
  · obtain ⟨y,c⟩ := Finset.card_eq_one.mp (show (R.kids x).card=1 by omega)
    have a := M.selected x
    have b := M.request x
    simp only [c,Finset.mem_singleton,exists_eq_left,forall_eq] at a b
    unfold volume
    rw [c,Finset.sum_singleton]
    unfold flag token
    rw [a,b]
    by_cases u : M.a y <;> by_cases v : M.b y <;> simp [u,v,p]
  have c : R.kids x=∅ := Finset.card_eq_zero.mp (by omega)
  rw [volume,c,Finset.sum_empty]
  unfold token
  split_ifs <;> omega

theorem countBound (h : ∀ x, x ≠ R.root → G.degree x ≤ 2) :
    Fintype.card V ≤ 1+M.volume R.root+3*M.flags := by
  have L := Finset.sum_le_sum (s:=R.tail)
    (fun x e => M.localSize (Finset.mem_erase.mp e).1 (h x (Finset.mem_erase.mp e).1))
  have S : ∑ x, M.volume x=∑ x ∈ R.tail, M.token x := R.collect (fun _ y => M.token y)
  have a : (∑ x ∈ R.tail, M.volume x)+M.volume R.root=∑ x, M.volume x :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have b : R.tail.card+1=Fintype.card V := by
    simpa [Rooted.tail] using Finset.card_erase_add_one (Finset.mem_univ R.root)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
      smul_eq_mul,mul_one] at L
  unfold flags
  omega

theorem volReq (q : M.b R.root) : M.volume R.root=G.degree R.root := by
  have h : M.volume R.root=∑ _ ∈ R.kids R.root, (1:ℕ) := by
    apply Finset.sum_congr rfl
    intro i t
    rw [token,ite_eq_right ((M.request _).mp q _ t)]
  simpa [R.rootCount] using h

theorem volSelected (q : M.a R.root) : M.volume R.root+1 ≤ 3*G.degree R.root := by
  obtain ⟨y,e,b⟩ := (M.selected _).mp q
  have l := Finset.sum_le_sum (s:=(R.kids R.root).erase y) (fun x _ => M.tokenBound x)
  have w : M.token y ≤ 2 := by rw [token,ite_eq_left b]; split <;> decide
  have h : 3*G.degree R.root=∑ _ ∈ R.kids R.root, (3:ℕ) := by simp [R.rootCount,mul_comm]
  unfold volume
  rw [h,←Finset.sum_erase_add _ _ e,←Finset.sum_erase_add (R.kids R.root) (fun _ => 3) e]
  omega

end Harmonic.Mark
