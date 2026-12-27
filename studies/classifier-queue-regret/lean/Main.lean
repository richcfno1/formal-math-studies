import Comparison
import Stopping
import Mirror

/-! Strictly ordered three-class counterexample to the Min-Cost conjecture. -/
noncomputable section
open Finset
open scoped Classical
namespace Queue

/-- Row k counts actual classes among jobs assigned classifier label k. -/
def confusion : Fin 3 → Fin 3 → ℕ := ![![1,0,0],![0,2,0],![1,0,1]]
def durations : Fin 3 → ℝ := ![1,3,6]
def rowMean (k : Fin 3) : ℝ :=
  (∑ i, (confusion k i : ℝ) * durations i) / ∑ i, (confusion k i : ℝ)

def known : Fin 3 → ℝ := ![1,3,3]
def mc := minCost 1 6 known
def alternative : Plan (Fin 3) := ⟨![0,0,1],known⟩

theorem rows : rowMean 0 = 1 ∧ rowMean 1 = 3 ∧ rowMean 2 = 7/2 := by
  norm_num [rowMean,confusion,durations,Fin.sum_univ_succ]

theorem admissible : Times 1 6 known := by
  refine ⟨by norm_num,by norm_num,?_,?_⟩ <;>
    norm_num [Fin.forall_fin_succ,known]

theorem witnesses :
    mc.slot = ![0,0,0] ∧ mc.key = known ∧
    offInc 1 6 known = 30 ∧ offDec 1 6 known = 39 ∧
    flow mc known 1 6 = 34 ∧ flow mc known 6 1 = 39 ∧
    flow alternative known 1 6 = 32 ∧ flow alternative known 6 1 = 42 := by
  constructor
  · funext i
    fin_cases i <;> norm_num [mc,minCost,block,known]
  refine ⟨rfl,?_⟩
  norm_num [flow,offInc,offDec,internal,pair,earlier,mc,minCost,block,alternative,
    sortedCost,ideal,known,cross,Fin.sum_univ_succ]

/-- The offline benchmark must respect each queue's internal order. -/
theorem counterexample :
    (∀ P : Plan (Fin 3), 30 ≤ flow P known 1 6 ∧ 39 ≤ flow P known 6 1) ∧
    (∃ P, flow P known 1 6 = 30) ∧ (∃ P, flow P known 6 1 = 39) ∧
    worst (risks 1 6 known alternative alternative) < worst (risks 1 6 known mc mc) := by
  obtain ⟨_,_,ha,hb,hm,hm',hr,hr'⟩ := witnesses
  have h₁ := offline_inc admissible
  have h₂ := offline_dec admissible
  rw [ha] at h₁
  rw [hb] at h₂
  exact ⟨fun P => ⟨h₁.1 P,h₂.1 P⟩,h₁.2,h₂.2,by norm_num [risks,ha,hb,hm,hm',hr,hr',worst]⟩

theorem complement_pair : ({0,1} : Finset (Fin 3))ᶜ = {2} := by decide

theorem complement_reverse : ({1,0} : Finset (Fin 3))ᶜ = {2} := by decide

theorem complement_all : ({2,0,1} : Finset (Fin 3))ᶜ = ∅ := by decide

theorem complement_one : ({0} : Finset (Fin 3))ᶜ = {1,2} := by decide

theorem static_pivot : Pivot (edge 1 6 known) (core 1 6 known) {0,1} 2 := by
  constructor
  all_goals try simp only [bill,complement_pair,complement_all]
  all_goals norm_num [core,edge,known,Fin.forall_fin_succ]

theorem adaptive_pivot : Pivot (wait 1 known) (delay 1 6 known) {0} 1 := by
  constructor <;> norm_num [bill,delay,wait,known,Fin.forall_fin_succ,
    complement_reverse,complement_one]

theorem four_values :
    Exact (Static 1 6 known) 3 ∧ Exact (Lottery (Static 1 6 known)) (12/5) ∧
    Exact (Adaptive 1 6 known) 2 ∧ Exact (Lottery (Adaptive 1 6 known)) (4/3) := by
  obtain ⟨h₁,h₂⟩ := (static_exact admissible).2 _ _ static_pivot
  obtain ⟨h₃,h₄⟩ := (adaptive_exact admissible).2 _ _ adaptive_pivot
  simp only [randomizedValue,price,bill,complement_pair,complement_one] at h₁ h₂ h₃ h₄
  norm_num [core,edge,wait,delay,known] at h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

/-- With row means 1, 2, 2 + e/2 the best adaptive regret is exactly
2e for small positive e. The Min-Cost regret stays at two. -/
theorem strict_family {e : ℝ} (he : 0 < e) (hu : e ≤ 1/2) :
    let b : Fin 3 → ℝ := ![1,2,2]
    let c := 3+e
    let P := minCost 1 c b
    worst (risks 1 c b P P) = 2 ∧
    Exact (Static 1 c b) (1+e) ∧ Exact (Adaptive 1 c b) (2*e) := by
  dsimp only
  let b : Fin 3 → ℝ := ![1,2,2]
  let c := 3+e
  have ht : Times 1 c b := by
    refine ⟨by norm_num,by unfold c; linarith,?_,?_⟩
    · norm_num [b,Fin.forall_fin_succ]
    norm_num [b,Fin.forall_fin_succ,c]
    constructor <;> linarith
  have hf : edge 1 c b = ![0,1,1] := by
    funext i
    fin_cases i <;> norm_num [edge,c,b] <;> linarith
  have h₀ : core 1 c b = ![2+e,1+e,1+e] := by
    funext i
    rw [core,hf]
    fin_cases i <;> norm_num [c] <;> ring
  have hw : wait 1 b = ![0,1,1] := by
    funext i
    fin_cases i <;> norm_num [wait,b]
  have hd : delay 1 c b = ![2+e,e,e] := by
    funext i
    fin_cases i <;> norm_num [delay,c,b] <;> rw [max_eq_left (by linarith)] <;> ring
  have hp : Pivot (edge 1 c b) (core 1 c b) {0,1} 2 := by
    constructor
    all_goals try simp only [bill,complement_pair,complement_all]
    all_goals norm_num [hf,h₀,Fin.forall_fin_succ]
    linarith
  have hq : Pivot (wait 1 b) (delay 1 c b) {0} 1 := by
    constructor
    all_goals try simp only [bill,complement_one,complement_reverse]
    all_goals norm_num [hw,hd,Fin.forall_fin_succ]
    all_goals linarith
  have h₁ := ((static_exact ht).2 _ _ hp).1
  have h₂ := ((adaptive_exact ht).2 _ _ hq).1
  simp only [bill,complement_pair,complement_one,hf,h₀,hw,hd] at h₁ h₂
  norm_num at h₁ h₂
  refine ⟨?_,?_,?_⟩
  · rw [mc_risks]
    change worst ((∑ i, edge 1 c b i),0) = 2
    norm_num [worst,hf,Fin.sum_univ_succ]
  · rw [min_eq_left (by linarith)] at h₁
    exact h₁
  · rw [min_eq_left (by linarith)] at h₂
    convert h₂ using 1
    ring

end Queue

/-! A direct check from the confusion matrix, independent of the pair-cost reduction. -/
namespace Queue

def tally (i j : Fin 3) : ℕ := if i = j then 1 else 0
def HasCounts (a b c d e : Fin 3) : Prop :=
  (∀ i, tally a i = confusion 0 i) ∧
  (∀ i, tally b i + tally c i = confusion 1 i) ∧
  (∀ i, tally d i + tally e i = confusion 2 i)

theorem scenarios (a b c d e : Fin 3) :
    HasCounts a b c d e ↔ a = 0 ∧ b = 1 ∧ c = 1 ∧
      ((d = 0 ∧ e = 2) ∨ (d = 2 ∧ e = 0)) := by
  have h1 : ∀ x : Fin 3, (∀ i, tally x i = confusion 0 i) ↔ x = 0 := by decide
  have h2 : ∀ x y : Fin 3, (∀ i, tally x i + tally y i = confusion 1 i) ↔
      x = 1 ∧ y = 1 := by decide
  have h3 : ∀ x y : Fin 3, (∀ i, tally x i + tally y i = confusion 2 i) ↔
      (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) := by decide
  rw [HasCounts,h1,h2,h3,and_assoc]

inductive Serves : List ℕ → List ℕ → List ℕ → List ℕ → Prop where
  | empty : Serves [] [] [] []
  | A {x i j k r} : Serves i j k r → Serves (x::i) j k (x::r)
  | B {x i j k r} : Serves i j k r → Serves i (x::j) k (x::r)
  | C {x i j k r} : Serves i j k r → Serves i j (x::k) (x::r)

def completion : List ℕ → ℕ
  | [] => 0
  | x::xs => (xs.length+1)*x + completion xs

theorem offline_small {r : List ℕ} (h : Serves [1] [3,3] [1,6] r) :
    30 ≤ completion r := by
  cases h
  all_goals rename_i h; cases h
  all_goals rename_i h; cases h
  all_goals rename_i h; cases h
  all_goals rename_i h; cases h
  all_goals rename_i h; cases h
  all_goals decide

theorem offline_large {r : List ℕ} (h : Serves [1] [3,3] [6,1] r) :
    39 ≤ completion r := by
  cases h
  all_goals rename_i h; cases h
  all_goals rename_i h; cases h
  all_goals rename_i h; cases h
  all_goals rename_i h; cases h
  all_goals rename_i h; cases h
  all_goals decide


def lengthAt (i : Fin 3) : ℕ := ![1,3,6] i

theorem same_duration (i : Fin 3) : (lengthAt i : ℝ) = durations i := by
  fin_cases i <;> norm_num [lengthAt,durations]

def queueCase (x y z u v : ℕ) (opt mcCost otherCost : ℕ) :=
  Serves [x] [y,z] [u,v] [x,y,z,u,v] ∧
  Serves [x] [y,z] [u,v] [x,y,u,z,v] ∧
  completion [x,y,z,u,v] = mcCost ∧ completion [x,y,u,z,v] = otherCost ∧
  (∃ r, Serves [x] [y,z] [u,v] r ∧ completion r = opt) ∧
  (∀ r, Serves [x] [y,z] [u,v] r → opt ≤ completion r)

theorem queue_small : queueCase 1 3 3 1 6 30 34 32 := by
  open Serves in
    exact ⟨A (B (B (C (C empty)))), A (B (C (B (C empty)))), rfl, rfl,
      ⟨_,A (C (B (B (C empty)))),rfl⟩,fun _ => offline_small⟩

theorem queue_large : queueCase 1 3 3 6 1 39 39 42 := by
  open Serves in
    exact ⟨A (B (B (C (C empty)))), A (B (C (B (C empty)))), rfl, rfl,
      ⟨_,A (B (B (C (C empty)))),rfl⟩,fun _ => offline_large⟩

theorem matrix_cases {a b c d e : Fin 3} (h : HasCounts a b c d e) :
    let run := queueCase (lengthAt a) (lengthAt b) (lengthAt c) (lengthAt d) (lengthAt e)
    run 30 34 32 ∨ run 39 39 42 := by
  rcases (scenarios a b c d e).mp h with
    ⟨rfl,rfl,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact Or.inl queue_small
  exact Or.inr queue_large

def order (swap : Bool) (a b c d e : ℕ) : List ℕ :=
  if swap then [a,b,d,c,e] else [a,b,c,d,e]

def AtMost (swap : Bool) (bound : ℕ) :=
  ∀ a b c d e : Fin 3, HasCounts a b c d e →
    let x := lengthAt a
    let y := lengthAt b
    let z := lengthAt c
    let u := lengthAt d
    let v := lengthAt e
    let plan := order swap x y z u v
    Serves [x] [y,z] [u,v] plan ∧
    ∀ r, Serves [x] [y,z] [u,v] r → completion plan ≤ completion r + bound

theorem direct_regret (bound : ℕ) :
    (AtMost false bound ↔ 4 ≤ bound) ∧ (AtMost true bound ↔ 3 ≤ bound) := by
  have hs : HasCounts 0 1 1 0 2 := (scenarios _ _ _ _ _).mpr (by decide)
  have hl : HasCounts 0 1 1 2 0 := (scenarios _ _ _ _ _).mpr (by decide)
  obtain ⟨_,_,ha,_,⟨r,hr,hr'⟩,_⟩ := queue_small
  obtain ⟨_,_,_,hb,⟨s,ht,ht'⟩,_⟩ := queue_large
  constructor
  · constructor
    · intro h
      have he : completion [1,3,3,1,6] ≤ completion r + bound := (h _ _ _ _ _ hs).2 r hr
      omega
    intro h a b c d e hm
    rcases matrix_cases hm with
      ⟨h₁,_,h₂,_,_,h₃⟩|⟨h₁,_,h₂,_,_,h₃⟩ <;> refine ⟨h₁,?_⟩ <;>
      intro t ht'' <;> dsimp [order] <;> have := h₃ t ht'' <;> omega
  constructor
  · intro h
    have he : completion [1,3,6,3,1] ≤ completion s + bound := (h _ _ _ _ _ hl).2 s ht
    omega
  intro h a b c d e hm
  rcases matrix_cases hm with
    ⟨_,h₁,_,h₂,_,h₃⟩|⟨_,h₁,_,h₂,_,h₃⟩ <;> refine ⟨h₁,?_⟩ <;>
    intro t ht'' <;> dsimp [order] <;> have := h₃ t ht'' <;> omega

theorem matrix_certified :
    rowMean 0 < rowMean 1 ∧ rowMean 1 < rowMean 2 ∧
    AtMost true 3 ∧ ¬ AtMost false 3 := by
  obtain ⟨h₀,h₁,h₂⟩ := rows
  exact ⟨by linarith,by linarith,(direct_regret 3).2.mpr le_rfl,
    fun h => (by decide : ¬ (4:ℕ) ≤ 3) ((direct_regret 3).1.mp h)⟩
end Queue
