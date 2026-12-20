import Last

namespace Lid
noncomputable section
open Finset
variable {S L : Finset ℕ} {a : ℕ → ℕ} {m n k i j x y : ℕ}

def term (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if n+1<k then n+1 else
    if n+1=k then k+1 else if n=k then k+2 else if n=k+1 then k+4 else
    term k n + term k (n-k)
termination_by n => n

theorem low (h : n<k) : term k n=n := by
  cases n with
  | zero => rw [term]
  | succ n => rw [term,ite_eq_left h]

theorem k0 (h : 1≤k) : term k k=k+1 := by
  cases k with
  | zero => omega
  | succ k => rw [term,ite_eq_right (by omega),ite_eq_left rfl]

theorem k1 (k : ℕ) : term k (k+1)=k+2 := by
  rw [term,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl]

theorem k2 (k : ℕ) : term k (k+2)=k+4 := by
  change term k (k+1+1)=_
  rw [term,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl]

theorem step (b : k+2≤n) : term k (n+1) = term k n + term k (n-k) := by
  rw [term,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega)]

def chain (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => term k (n+1) + chain k (n-(k-3))
termination_by n => n

theorem unroll (hk : 3≤k) (n : ℕ) :
    chain k n=term k n+chain k (n-(k-2)) := by
  cases n with
  | zero => simp [term,chain]
  | succ n => rw [chain,show n+1-(k-2)=n-(k-3) by omega]

theorem short_chain (hk : 3≤k) (h : n≤k-2) : chain k n=n := by
  rw [unroll hk,low (by omega : n<k),Nat.sub_eq_zero_of_le h,chain,add_zero]

theorem dominates (p : Source (band k 2) a) (hk : 3≤k) (h : Legal (band k 2) m L)
    (e : ∀ i, 1≤i → i≤m → a i=term k i) :
    ∑ i ∈ L,a i ≤ chain k m := by
  induction m using Nat.strong_induction_on generalizing L with
  | ind m ih =>
    by_cases z : m=0
    · subst m
      rw [empty_sum h,chain]
    obtain ⟨T,q,t⟩ := peel p h
    have g := ih _ (by omega : m-(k-2)<m) q (fun i b d => e i b (by omega))
    rw [unroll hk,e m (by omega) le_rfl |>.symm]
    omega

end
end Lid
