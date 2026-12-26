import Minimax

/-! A five-node acyclic network in which greedy sensor choice has no
positive uniform approximation factor for reduction of the target radius. -/

noncomputable section
namespace Preview.Net

/-- The two unit leaves 0 and 1 feed node 3. Its output and the
small independent input at 2 feed target 4. -/
def forkK (i j : Fin 5) : ℝ :=
  if i = 3 then (if j = 0 then 1 else 0) + (if j = 1 then 1 else 0)
  else if i = 4 then (if j = 3 then 1 else 0) + (if j = 2 then 1 else 0)
  else 0

theorem forkSum (i : Fin 5) (x : Fin 5 → ℝ) :
    (∑ j, forkK i j * x j) =
      if i = 3 then x 0 + x 1 else if i = 4 then x 3 + x 2 else 0 := by
  by_cases h : i = 3
  · simp [forkK,h,add_mul,ite_mul,Finset.sum_add_distrib]
  by_cases k : i = 4 <;> simp [forkK,h,k,add_mul,ite_mul,Finset.sum_add_distrib]

def fork : Net (Fin 5) where
  K := forkK
  w i := if i = 3 then 3 else if i = 4 then 6 else 1
  pos := by intro i; split_ifs <;> norm_num
  nonneg := by intro i j; unfold forkK; split_ifs <;> norm_num
  strict := by
    intro i
    rw [forkSum]
    norm_num [Fin.ext_iff]
    split_ifs <;> norm_num

def forkData {ε : ℝ} (hp : 0 < ε) : Data (Fin 5) where
  a i := if i = 0 ∨ i = 1 then 1 else if i = 2 then ε else 0
  d := 0
  W i := if i = 4 then 2 else 1
  base := by intro i; simp only [Pi.zero_apply]; split_ifs <;> first | exact hp.le | norm_num
  noise := le_rfl
  half := by intro i; simp only [Pi.zero_apply]; split_ifs <;> norm_num

variable {ε : ℝ} (hp : 0 < ε) (hs : ε < 1)

theorem forkEq (S : Finset (Fin 5)) (i : Fin 5) :
    fork.val (forkData hp) S i =
      min ((forkData hp).W i) (max 0 ((forkData hp).rad S i +
        if i = 3 then fork.val (forkData hp) S 0 + fork.val (forkData hp) S 1 else
        if i = 4 then fork.val (forkData hp) S 3 + fork.val (forkData hp) S 2 else 0)) := by
  unfold val
  rw [eqn,mix]
  simp only [fork, forkSum, Pi.zero_apply]

include hs in
theorem forkValue (S : Finset (Fin 5)) :
    fork.val (forkData hp) S 4 =
      (if 0 ∈ S ∧ 1 ∈ S then 0 else 1) + (if 2 ∈ S then 0 else ε) := by
  have h₀ : fork.val (forkData hp) S 0 = if 0 ∈ S then 0 else 1 := by
    rw [forkEq]
    by_cases h : 0 ∈ S <;> norm_num [Data.rad, forkData, Fin.reduceFinMk, Fin.reduceEq,h]
  have h₁ : fork.val (forkData hp) S 1 = if 1 ∈ S then 0 else 1 := by
    rw [forkEq]
    by_cases h : 1 ∈ S <;> norm_num [Data.rad, forkData, Fin.reduceFinMk, Fin.reduceEq,h]
  have h₂ : fork.val (forkData hp) S 2 = if 2 ∈ S then 0 else ε := by
    rw [forkEq]
    by_cases h : 2 ∈ S <;> norm_num [Data.rad, forkData, Fin.reduceFinMk, Fin.reduceEq,h, hp.le,hs.le]
  have h₃ : fork.val (forkData hp) S 3 = if 0 ∈ S ∧ 1 ∈ S then 0 else 1 := by
    rw [forkEq, h₀, h₁]
    by_cases h : 0 ∈ S <;> by_cases k : 1 ∈ S <;>
      norm_num [Data.rad, forkData, Fin.reduceFinMk, Fin.reduceEq,h,k]
  rw [forkEq, h₃, h₂]
  norm_num [Data.rad, forkData, Fin.reduceFinMk, Fin.reduceEq]
  split_ifs <;> rw [max_eq_right (by linarith),min_eq_right (by linarith)]

include hs in
theorem forkGreedy :
    fork.val (forkData hp) ∅ 4 = 1 + ε ∧
    fork.val (forkData hp) {2} 4 = 1 ∧
    (∀ i : Fin 5, i ≠ 2 →
      fork.val (forkData hp) {2} 4 < fork.val (forkData hp) {i} 4) ∧
    (∀ i : Fin 5, fork.val (forkData hp) {2,i} 4 = 1) ∧
    fork.val (forkData hp) {0,1} 4 = ε := by
  have ht (i : Fin 5) : ¬ ((0 : Fin 5) = i ∧ (1 : Fin 5) = i) :=
    fun h => (show (0 : Fin 5) ≠ 1 by decide) (h.1.trans h.2.symm)
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [forkValue hp hs]
  · norm_num [forkValue hp hs,Fin.reduceEq]
  · intro i hi
    norm_num [forkValue hp hs,Fin.reduceEq,Ne.symm hi,ht,hp]
  · intro i
    norm_num [forkValue hp hs,Fin.reduceEq,ht]
  · norm_num [forkValue hp hs,Fin.reduceEq]

include hs in
theorem forkBudget (S : Finset (Fin 5)) (hS : S.card ≤ 2) :
    ε ≤ fork.val (forkData hp) S 4 := by
  rw [forkValue hp hs]
  by_cases h : 0 ∈ S ∧ 1 ∈ S
  · have hn : (2 : Fin 5) ∉ S := by
      intro h₂
      have hsub : ({0,1,2} : Finset (Fin 5)) ⊆ S := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact h.1
        · exact h.2
        · exact h₂
      have hc := (Finset.card_le_card hsub).trans hS
      norm_num [Finset.card_insert_of_notMem, Fin.reduceEq] at hc
    simp [h,hn]
  rw [ite_eq_right h]
  split <;> linarith

include hs in
theorem forkMinimax (t : ℝ) :
    fork.possible (forkData hp) 2 (target 4 t) ↔ ε ≤ t := by
  rw [minimax]
  constructor
  · rintro ⟨S,hS,h⟩
    exact (forkBudget hp hs S hS).trans h
  intro h
  refine ⟨{0,1},by decide,?_⟩
  change fork.val (forkData hp) {0,1} 4 ≤ t
  rw [(forkGreedy hp hs).2.2.2.2]
  exact h

/-- For any proposed positive fraction of the optimal reduction, a unique
greedy first step locks every continuation below that fraction. The comparison
pair realizes the exact two-query minimax value even among adaptive policies. -/
theorem greedyGap (c : ℝ) (hc : 0 < c) :
    ∃ D : Data (Fin 5),
      (∀ i : Fin 5, i ≠ 2 → fork.val D {2} 4 < fork.val D {i} 4) ∧
      (∀ t, fork.possible D 2 (target 4 t) ↔ fork.val D {0,1} 4 ≤ t) ∧
      fork.val D ∅ 4 - fork.val D {0,1} 4 = 1 ∧
      ∀ i : Fin 5, fork.val D ∅ 4 - fork.val D {2,i} 4 <
        c * (fork.val D ∅ 4 - fork.val D {0,1} 4) := by
  let e := min c 1 / 2
  have he : 0 < e := half_pos (lt_min hc zero_lt_one)
  have hu : e < 1 := by unfold e; linarith [min_le_right c (1 : ℝ)]
  have hl : e < c := by unfold e; linarith [min_le_left c (1 : ℝ)]
  obtain ⟨h₀,_,hi,hs,hb⟩ := forkGreedy he hu
  refine ⟨forkData he,hi,fun t => ?_,?_,fun i => ?_⟩
  · rw [hb]; exact forkMinimax he hu t
  · rw [h₀,hb]; ring
  · rw [h₀,hs,hb]
    linarith

end Preview.Net
