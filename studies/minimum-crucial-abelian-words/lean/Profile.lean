import Deficit
namespace Minimum
open Finset
theorem sum_le {R : Type} [DecidableEq R] {s : Finset R} {f g : R → ℕ}
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ne ih =>
    rw [sum_insert ne, sum_insert ne]
    exact Nat.add_le_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem triple {R : Type} [DecidableEq R] {f p : R → ℕ} {s : Finset R} {m : ℕ}
    (inj : Function.Injective p) (hf : ∀ i ∈ s, f i<m) (hc : 2*m<s.card) :
    ∃ i j l, p i < p j ∧ p j < p l ∧ i ∈ s ∧ j ∈ s ∧ l ∈ s ∧ f i=f l := by
  obtain ⟨b,hb⟩ : ∃ b, 2 < (s.filter (fun i => f i=b)).card := by
    by_contra hn
    have e := card_eq_sum_card_fiberwise (s:=s) (t:=range m) (f:=f)
      (fun i hi => mem_range.mpr (hf i hi))
    have w : (∑ b ∈ range m, (s.filter (fun i => f i=b)).card) ≤ ∑ _ ∈ range m, 2 :=
      sum_le (fun i _ => le_of_not_gt (fun g => hn ⟨i,g⟩))
    rw [sum_const_nat (f:=fun _ : ℕ => 2) (m:=2) (by intros; rfl),card_range] at w
    omega
  obtain ⟨i,hi,j,hj,l,hl,ij,il,jl⟩ := two_lt_card.mp hb
  simp only [mem_filter] at hi hj hl
  have a := inj.ne ij
  have c := inj.ne il
  have d := inj.ne jl
  rcases lt_or_gt_of_ne a with a|a
  · rcases lt_or_gt_of_ne d with d|d
    · exact ⟨i,j,l,a,d,hi.1,hj.1,hl.1,hi.2.trans hl.2.symm⟩
    rcases lt_or_gt_of_ne c with c|c
    · exact ⟨i,l,j,c,d,hi.1,hl.1,hj.1,hi.2.trans hj.2.symm⟩
    · exact ⟨l,i,j,c,a,hl.1,hi.1,hj.1,hl.2.trans hj.2.symm⟩
  · rcases lt_or_gt_of_ne c with c|c
    · exact ⟨j,i,l,a,c,hj.1,hi.1,hl.1,hj.2.trans hl.2.symm⟩
    rcases lt_or_gt_of_ne d with d|d
    · exact ⟨j,l,i,d,c,hj.1,hl.1,hi.1,hj.2.trans hi.2.symm⟩
    · exact ⟨l,j,i,d,a,hl.1,hj.1,hi.1,hl.2.trans hi.2.symm⟩

/-- Block widths, block multiplicities and all their prefix comparisons. -/
structure Profile (n k : ℕ) where
  size : 4 ≤ k
  p : Fin n → ℕ
  M : Fin n → Fin n → ℕ
  N : Fin n
  last : ∀ i, p i≤p N
  width : ∀ i, 0<p i
  pos : ∀ i, 0<M i i
  total : (∑ i, M N i) ≤ p N
  compare : ∀ (i j x : Fin n) (t s : ℕ), 0<t → t≤k → 0<s → s≤k →
    t*p i ≤ s*p j → t*M i x+tick j x ≤ s*M j x+tick i x

namespace Profile
variable {n k : ℕ} (P : Profile n k) {i j : Fin n}

include P in
theorem kp : 0<k := by have := P.size; omega
include P in
theorem np : 0<n := by have := P.N.isLt; omega

theorem less (ne : i≠j) (leq : P.p i ≤ P.p j) : P.M i j < P.M j j := by
  have a := P.compare i j j 1 1 (by decide) P.kp (by decide) P.kp (by simpa)
  simp [tick,ne] at a
  omega

theorem mono (leq : P.p i ≤ P.p j) (x : Fin n) : P.M i x ≤ P.M j x := by
  have a := P.compare i j x k k P.kp le_rfl P.kp le_rfl (Nat.mul_le_mul_left _ leq)
  by_contra hn
  have b := Nat.mul_le_mul_left k (show P.M j x + 1 ≤ P.M i x by omega)
  rw [Nat.mul_add,Nat.mul_one] at b
  have := P.size
  unfold tick at a
  split at a <;> split at a <;> omega

theorem inj : Function.Injective P.p := by
  intro i j h
  by_contra hn
  exact (Nat.not_le_of_lt (P.less hn h.le)) (P.mono h.ge j)

theorem cmp {t s : ℕ} (a : Fin n) (pt : 0<t) (lt : t≤k) (ps : 0<s) (ls : s≤k)
    (h : t*P.M i a + tick j a > s*P.M j a + tick i a) :
    s*P.p j < t*P.p i := by
  exact Nat.lt_of_not_le (fun g => Nat.not_le_of_lt h (P.compare i j a t s pt lt ps ls g))

abbrev y (i : Fin n) := P.M P.N i

def rare := univ.filter (fun i => i≠P.N ∧ P.y i<k)

theorem mem {x : Fin n} : x ∈ P.rare ↔ x≠P.N ∧ P.y x<k := by simp [rare]

theorem few : P.rare.card ≤ 2*k := by
  let f (i : Fin n) := (k*P.p i-1)/P.p P.N
  have pp := P.width P.N
  have kp := P.kp
  have hf (i : Fin n) (_ : i ∈ P.rare) : f i<k := by
    apply (Nat.div_lt_iff_lt_mul pp).mpr
    have := Nat.mul_le_mul_left k (P.last i)
    have := Nat.mul_pos kp (P.width i)
    omega
  by_contra hn
  obtain ⟨i,j,l,a,b,hi,hj,_,ef⟩ := triple P.inj hf (Nat.lt_of_not_le hn)
  have g := (P.mem.mp hj)
  have nji : i≠j := fun h => by subst j; omega
  have njl : l≠j := fun h => by subst l; omega
  have nnj := Ne.symm g.1
  have u := P.less nji a.le
  have v := P.mono b.le j
  have w : f i*P.y j ≤ k*P.M i j := by
    by_cases z : f i=0
    · simp [z]
    have h : f i * P.p P.N ≤ k*P.p i :=
      (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    have q := P.compare P.N i j (f i) k (Nat.pos_of_ne_zero z) (hf i hi).le kp le_rfl h
    simpa [tick,nji,nnj] using q
  have c : k*P.p l ≤ (f i+1)*P.p P.N := by
    have d := Nat.lt_mul_div_succ (k*P.p l-1) pp
    rw [ef,Nat.mul_comm (f l+1)]
    unfold f
    omega
  have d := P.compare l P.N j k (f i+1) kp le_rfl (by omega) (hf i hi) c
  simp only [tick,njl,nnj,ite_false,Nat.add_zero,Nat.succ_mul] at d
  have e := Nat.mul_le_mul_left k (show P.M i j+1≤P.M l j by omega)
  rw [Nat.mul_add,Nat.mul_one] at e
  unfold y at *
  omega

end Profile
end Minimum
