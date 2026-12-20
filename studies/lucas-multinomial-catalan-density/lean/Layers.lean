import Rank

noncomputable section
namespace Cera
open Finset Filter Topology

def Valid (U : Sequence) : Prop := ∀ n, 0 < n → U n ≠ 0

def fac (U : Sequence) (n : ℕ) := ∏ i ∈ range n, (U (i+1)).natAbs

def v (p : ℕ) (x : ℕ) := x.factorization p

variable {U : Sequence} {p i j n x M : ℕ}

theorem Valid.pos (hu : Valid U) (hn : 0 < n) : 0 < (U n).natAbs :=
  Int.natAbs_pos.mpr (hu n hn)

theorem Valid.fac_pos (hu : Valid U) (n : ℕ) : 0 < fac U n :=
  prod_pos fun i _ => hu.pos (Nat.succ_pos i)

theorem dvd_fac (hi : 0 < i) (h : i ≤ n) : (U i).natAbs ∣ fac U n := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact dvd_prod_of_mem (fun i => (U (i+1)).natAbs) (mem_range.mpr h)

theorem Valid.fac_bound (hu : Valid U) (hi : 0 < i) (h : i ≤ n) :
    (U i).natAbs ≤ fac U n :=
  Nat.le_of_dvd (hu.fac_pos _) (dvd_fac hi h)

theorem v_bound (hp : p.Prime) (hx : 0 < x) : v p x ≤ x := by
  by_contra! he
  have hd := (hp.pow_dvd_iff_le_factorization hx.ne').mpr he
  have hh := Nat.le_of_dvd hx hd
  exact (Nat.lt_pow_self hp.one_lt (n:=x.succ)).not_ge (by omega)

theorem v_sum (hp : p.Prime) (hx : 0 < x) (hM : x ≤ M) :
    v p x = ∑ i ∈ range M, if p^(i+1) ∣ x then 1 else 0 := by
  have h : v p x ≤ M := (v_bound hp hx).trans hM
  rw [sum_boole]
  have e : (range M).filter (fun i => p^(i+1) ∣ x) = range (v p x) := by
    ext i
    simp only [mem_filter,mem_range,hp.pow_dvd_iff_le_factorization hx.ne']
    unfold v at *
    omega
  rw [e,card_range,Nat.cast_id]

theorem Valid.v_fac (hu : Valid U) (p n : ℕ) :
    v p (fac U n) = ∑ i ∈ range n, v p (U (i+1)).natAbs :=
  Nat.factorization_prod_apply (fun i _ => (hu.pos (n:=i+1) (by omega)).ne')

def Ranked.d (hr : Ranked U p) (i : ℕ) := (hr i).choose

theorem Ranked.pos (hr : Ranked U p) (i : ℕ) : 0 < hr.d i := (hr i).choose_spec.1

theorem Ranked.test (hr : Ranked U p) (i n : ℕ) :
    p^(i+1) ∣ (U n).natAbs ↔ hr.d i ∣ n := (hr i).choose_spec.2 n

theorem Ranked.chain (hr : Ranked U p) (h : i ≤ j) : hr.d i ∣ hr.d j := by
  rw [← hr.test]
  exact dvd_trans (pow_dvd_pow p (Nat.succ_le_succ h)) ((hr.test _ _).mpr (dvd_refl _))

theorem Ranked.large (hr : Ranked U p) (hu : Valid U) (h : hr.d i ≤ n) :
    p^(i+1) ≤ fac U n := by
  have hd := (hr.test i (hr.d i)).mpr (dvd_refl _)
  exact (Nat.le_of_dvd (hu.pos (hr.pos _)) hd).trans (hu.fac_bound (hr.pos i) h)

theorem Ranked.escape (hr : Ranked U p) (hp : p.Prime) (hu : Valid U)
    (h : fac U n ≤ i) : n < hr.d i := by
  by_contra! hh
  have he := hr.large hu hh
  have hx : i+1 < p^(i+1) := Nat.lt_pow_self hp.one_lt
  omega

theorem Ranked.index (hr : Ranked U p) (hu : Valid U)
    (h : hr.d i ≤ n) : p ≤ fac U n :=
  (Nat.le_self_pow (Nat.succ_ne_zero _) p).trans (hr.large hu h)

theorem Ranked.factorial (hr : Ranked U p) (hp : p.Prime) (hu : Valid U)
    (hm : fac U n ≤ M) : v p (fac U n) = ∑ i ∈ range M, n / hr.d i := by
  rw [hu.v_fac]
  calc
    _ = ∑ k ∈ range n, ∑ i ∈ range M, if hr.d i ∣ k+1 then 1 else 0 := by
      apply sum_congr rfl
      intro k hk
      rw [v_sum hp (hu.pos (by omega))
        ((hu.fac_bound (by omega) (show k+1 ≤ n from mem_range.mp hk)).trans hm)]
      simp_rw [hr.test]
    _ = _ := by rw [sum_comm];simp_rw [sum_boole,Nat.card_multiples,Nat.cast_id]

end Cera
