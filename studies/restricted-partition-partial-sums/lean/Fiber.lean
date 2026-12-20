import Optimal
open Finset
namespace PartialSums
abbrev Tuple (m : ℕ) := Fin m → ℕ

variable {m b n : ℕ} {V T K L : Tuple m}

def weight (V K : Tuple m) := ∑ i, V i * K i
def exponent (b : ℕ) (T K : Tuple m) : Tuple m := fun i => read b (T i) (K i)
def admissible (b n : ℕ) (V K : Tuple m) := Rows b 2 univ K ∧ weight V K = n
def validV (V : Tuple m) := (∀ i, 0 < V i) ∧ StrictMono V
def validT (T : Tuple m) := ∀ i, 0 < T i
def injectiveT (T : Tuple m) := ∀ i j, T i = 1 → T j = 1 → i = j

def modified (b : ℕ) (K : Tuple m) :=
  Nat.multinomial univ (fun i => read b 2 (K i)) % 2

def decode {m n : ℕ} (u : Fin m → Fin (n+1)) : Tuple m := fun i => (u i).val

open Classical in
noncomputable def coefficient (b n : ℕ) (V T E : Tuple m) : ℕ :=
  ∑ u : Fin m → Fin (n+1),
    if admissible b n V (decode u) ∧ exponent b T (decode u) = E then modified b (decode u)
    else 0

theorem bounded (hv : validV V) (hk : admissible b n V K) (i : Fin m) : K i ≤ n := by
  calc
    K i ≤ V i * K i := Nat.le_mul_of_pos_left _ (hv.1 i)
    _ ≤ weight V K := single_le_sum (f:=fun j => V j * K j) (fun _ _ => Nat.zero_le _) (mem_univ i)
    _ = _ := hk.2

theorem collected (hv : validV V) (E : Tuple m) :
    0 < coefficient b n V T E ↔
    ∃ K, admissible b n V K ∧ exponent b T K = E ∧ Survives b 2 univ K := by
  classical
  unfold coefficient
  rw [sum_pos_iff_of_nonneg]
  · constructor
    · rintro ⟨u,_,h⟩
      split at h
      · rename_i hh
        exact ⟨decode u,hh.1,hh.2,Nat.ne_of_gt h⟩
      · omega
    · rintro ⟨K,hk,he,hm⟩
      let u : Fin m → Fin (n+1) := fun i => ⟨K i,Nat.lt_succ_of_le (bounded hv hk i)⟩
      refine ⟨u,mem_univ _,?_⟩
      rw [show decode u = K from rfl,ite_eq_left ⟨hk,he⟩]
      exact Nat.pos_of_ne_zero hm
  · intros; omega

theorem readUnique (hb : 2 ≤ b) (ht : validT T) (hv : validV V) (hi : injectiveT T)
    (hk : admissible b n V K) (hl : admissible b n V L)
    (he : exponent b T K = exponent b T L) : K = L := by
  have regular (j : Fin m) (hj : T j ≠ 1) : K j = L j := by
    have hu : 2 ≤ T j := by have := ht j; omega
    exact read_inj hb hu (fun l => (hk.1 j (mem_univ _) l).trans_le hu)
      (fun l => (hl.1 j (mem_univ _) l).trans_le hu) (congrFun he j)
  funext i
  by_cases h : T i = 1
  · have hu := hk.2.trans hl.2.symm
    unfold weight at hu
    have e : ∑ j ∈ univ.erase i, V j * K j = ∑ j ∈ univ.erase i, V j * L j := by
      apply sum_congr rfl
      intro j hj
      rw [regular j (fun hj' => (mem_erase.mp hj).1 (hi j i hj' h))]
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase univ (fun j => V j * L j)
      (mem_univ i),e] at hu
    exact Nat.eq_of_mul_eq_mul_left (hv.1 i) (Nat.add_right_cancel hu)
  · exact regular i h

end PartialSums
