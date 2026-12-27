import WeightedAtoms

/-! Rigidity and deficit control at the five-atom capacity threshold. -/

namespace OddCut
open Finset
noncomputable section

def deficit (d r : ℝ) : ℝ := d - 2*r - 4*d*Real.sqrt r

def spread (m : I → ℝ) (i : I) (q : ℝ) : ℝ :=
  (m (nx i)-q)^2 + (m (pv i)-q)^2 +
    (m (nx (nx i))-q)^2 + (m (pv (pv i))-q)^2

def peak (q : ℝ) (i j : I) : ℝ := if j = i then 1-4*q else q

variable {V : Type} [Fintype V] {w : V → ℝ} {A : V → V → ℝ}
    {d r : ℝ} {a : V → I}

theorem pair_spread {b c q : ℝ} (hs : 2*q ≤ b+c) (hu : b+c ≤ 1)
    (he : q^2 ≤ b*c) :
    (b-q)^2+(c-q)^2 ≤ b+c-2*q := by
  nlinarith [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hs)]

theorem five_stability (h : RingModel w A a d) (hin : Function.Injective a)
    (hd : 0 < d) (hr : 0 ≤ distance w A) (x : V) (hx : avg w (A x) = d) :
    let i := a x
    let r := distance w A
    d * spread (size w a) i (Real.sqrt r) +
      (joint w A a i (nx i)-r) + (joint w A a (pv i) i-r) ≤ deficit d r := by
  dsimp only
  let i := a x
  have hi := incident h hin x
  rw [hx] at hi
  have hp (j : I) := mass_nonneg h.prob (cell a j)
  have hs := size_total h.prob a
  rw [around _ i] at hs
  have p1 := pair_sqrt h (nx i)
  have p2 := pair_sqrt h (pv (pv i))
  have q1 := join_cap h (nx i)
  have q2 := join_cap h (pv (pv i))
  simp only [adjacent, nx_pv] at p1 p2 q2
  have h1 := pair_spread p1 (by
      linarith [show 0 ≤ size w a i from hp i,show 0 ≤ size w a (pv i) from hp (pv i),
        show 0 ≤ size w a (pv (pv i)) from hp (pv (pv i))]) ((Real.sq_sqrt hr).trans_le q1)
  have h2 := pair_spread p2 (by
      linarith [show 0 ≤ size w a i from hp i,show 0 ≤ size w a (nx i) from hp (nx i),
        show 0 ≤ size w a (nx (nx i)) from hp (nx (nx i))]) ((Real.sq_sqrt hr).trans_le q2)
  unfold spread deficit
  linarith only [hi,congrArg (d*·) hs,mul_le_mul_of_nonneg_left (add_le_add h1 h2) hd.le]

theorem spread_eq {m : I → ℝ} {i : I} {q : ℝ}
    (hs : ∑ j, m j = 1) (hz : spread m i q = 0) : m = peak q i := by
  rw [around _ i] at hs
  unfold spread at hz
  have n (j : I) := sq_nonneg (m j-q)
  have z (j : I) (h : (m j-q)^2 = 0) := sub_eq_zero.mp (sq_eq_zero_iff.mp h)
  have h₁ := z (nx i) (by linarith [n (nx i),n (pv i),n (nx (nx i)),n (pv (pv i))])
  have h₂ := z (pv i) (by linarith [n (nx i),n (pv i),n (nx (nx i)),n (pv (pv i))])
  have h₃ := z (nx (nx i)) (by linarith [n (nx i),n (pv i),n (nx (nx i)),n (pv (pv i))])
  have h₄ := z (pv (pv i)) (by linarith [n (nx i),n (pv i),n (nx (nx i)),n (pv (pv i))])
  have ne : ∀ k, nx k ≠ k ∧ pv k ≠ k ∧ nx (nx k) ≠ k ∧ pv (pv k) ≠ k := by decide
  funext j
  rcases five_places i j with rfl|rfl|rfl|rfl|rfl <;>
    simp only [peak, ne, ite_true, ite_false] <;> linarith

/-- The masses and the five weighted edge masses are determined by the
threshold. Since the classes are singletons this determines the kernel. -/
theorem capacity_boundary (ht : 3 < 8*d) (hu : 5*d ≤ 2) :
    At d (critical d ^ 2) 5 ∧
    ∀ (w : I → ℝ) (A : I → I → ℝ), Fixed w A d (critical d ^ 2) →
      ∃ a i, Function.Bijective a ∧ RingModel w A a d ∧
        size w a = peak (critical d) i ∧
        ∀ j, joint w A a j (nx j) = critical d ^ 2 := by
  have hd : 0 < d := by linarith
  obtain ⟨hq,he⟩ := critical_equation hd
  have hr : Region d (critical d ^ 2) := by
    rcases hu.eq_or_lt with h | h
    · have h₂ : d = 2/5 := by linarith
      have h₃ : critical d = 1/5 := by
        have hz : (critical d-1/5)*(critical d+1) = 0 := by
          rw [h₂] at he ⊢
          linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by linarith))
      rw [h₃,h₂]
      norm_num [Region]
    obtain ⟨h₁,h₂,h₃⟩ := distinct_thresholds ht h
    exact ⟨hu,(h₁.trans h₂).le,h₃.le,fun e => (h₃.ne e).elim⟩
  refine ⟨weighted_five ht hr ((fits_iff hd (sq_nonneg _)).mpr le_rfl),?_⟩
  rintro w A ⟨hf,hr',x,hx⟩
  obtain ⟨a,ha⟩ := extend hf ht
  let i := a x
  have hi := (Fintype.bijective_iff_surjective_and_card a).mpr ⟨ha.onto,rfl⟩
  have hh := five_stability ha hi.1 hd (hr'.symm ▸ sq_nonneg _) x hx
  dsimp only at hh
  rw [hr',deficit,Real.sqrt_sq hq.le] at hh
  have hc (j : I) : critical d ^ 2 ≤ joint w A a j (nx j) :=
    hr'.symm.trans_le ((distance_le _ _ _).trans_eq (seam_loss ha j))
  have hp := hc (pv i)
  rw [nx_pv] at hp
  have hn : 0 ≤ spread (size w a) i (critical d) := by
    unfold spread
    exact add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (sq_nonneg _)
  have hz : d * spread (size w a) i (critical d) = 0 :=
    le_antisymm (by linarith [hc i]) (mul_nonneg hd.le hn)
  have hm := spread_eq (size_total ha.prob a) ((mul_eq_zero.mp hz).resolve_left hd.ne')
  refine ⟨a,i,hi,ha,hm,fun j => le_antisymm ?_ (hc j)⟩
  by_cases hj : j = i
  · rw [hj]
    linarith
  by_cases hk : nx j = i
  · have hji : j = pv i := by rw [←hk,pv_nx]
    rw [hk,hji]
    linarith [hc i]
  have h0 := hole_pos ha j
  rw [hole,hm,peak,peak,ite_eq_right hj,ite_eq_right hk] at h0
  linarith
end
end OddCut
