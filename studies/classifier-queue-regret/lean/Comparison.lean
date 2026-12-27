import Reductions

/-! Exact values and the performance of Min-Cost in the two-pull family. -/
noncomputable section
open Finset
open scoped Classical
namespace Queue

variable {I : Type} [Fintype I] [LinearOrder I]
variable {b : I → ℝ} {a c : ℝ} {S : Finset I}

def minCost (a c : ℝ) (b : I → ℝ) : Plan I := ⟨fun i => block a c (b i),b⟩

theorem mc_risks (a c : ℝ) (b : I → ℝ) :
    risks a c b (minCost a c b) (minCost a c b) = ((∑ i, edge a c b i),0) := by
  have h₀ := place_sorted (S:=univ) (a:=a) (c:=c) (b:=b) (by simp [Cut])
  have he : place a c b univ = fun i => block a c (b i) := by funext i; simp [place]
  rw [he] at h₀
  simp [risks,splitInc,splitDec,internal_sorted h₀,minCost,edge,block_inc,block_dec]

theorem static_ratio (ht : Times a c b) {r : Risk} (hr : Lottery (Static a c b) r) :
    worst (risks a c b (minCost a c b) (minCost a c b)) ≤ 2 * worst r := by
  have hm : (∑ i, edge a c b i) ≤ r.1 + r.2 := by
    induction hr with
    | blend t ht ht' _ _ h₁ h₂ =>
      simp only [mix]
      linear_combination (1-t)*h₁ + t*h₂
    | pure hr =>
      obtain ⟨S,h₁,h₂⟩ := (static_model ht).lower _ hr
      rw [← sum_add_sum_compl S]
      refine add_le_add h₁ (le_trans ?_ h₂)
      refine sum_le_sum fun i _ => ?_
      unfold core edge
      linarith [min_le_left (b i-a) (c-b i),min_le_right (b i-a) (c-b i)]
  rw [mc_risks,worst,max_eq_left (sum_nonneg (fun i _ => (static_charges ht).lo i)),worst]
  linarith [le_max_left r.1 r.2,le_max_right r.1 r.2]

def Solve (p q : I → ℝ) (F : Risk → Prop) :=
  ((∑ i, p i) = 0 → Exact F 0 ∧ Exact (Lottery F) 0) ∧
  (∀ S i, Pivot p q S i →
    Exact F (min (bill p q S).2 (bill p q (insert i S)).1) ∧
    Exact (Lottery F) (randomizedValue p q S i))

theorem static_exact (ht : Times a c b) :
    Solve (edge a c b) (core a c b) (Static a c b) := by
  refine ⟨zero_case (static_model ht),fun S i hp =>
    ⟨deterministic (static_model ht) hp,randomized (static_model ht) hp ?_⟩⟩
  unfold core
  linarith [ht.distinct]

theorem adaptive_exact (ht : Times a c b) :
    Solve (wait a b) (delay a c b) (Adaptive a c b) := by
  have hm := adaptive_model ht
  constructor
  · intro h
    exact ⟨strip (zero_case hm h).1,strip_lottery (zero_case hm h).2⟩
  intro S i hp
  refine ⟨strip (deterministic hm hp),strip_lottery (randomized hm hp ?_)⟩
  unfold wait delay
  linarith [ht.distinct,le_max_left (a+c-2*b i) 0,le_max_right (a+c-2*b i) 0]

theorem midpoint_gap {m : ℝ} (ha : 0 < a) (hac : a < c) (hm : 2*m = a+c)
    (I : Type) [Fintype I] [LinearOrder I] :
    Exact (Adaptive a c (fun _ : I => m)) 0 ∧
    Exact (Lottery (Static a c (fun _ : I => m)))
      (Fintype.card I * (m-a) / 2) := by
  let b := fun _ : I => m
  have ht : Times a c b := ⟨ha,hac,fun _ => by unfold b; linarith,
    fun _ => by unfold b; linarith⟩
  have h₀ : edge a c b = fun _ => m-a := by
    funext i
    simp only [edge,b,min_eq_left (show m-a ≤ c-m by linarith)]
  have h₁ : core a c b = fun _ => m-a := by
    funext i
    rw [core,h₀]
    linarith
  constructor
  · constructor
    · intro r hr
      obtain ⟨_,hle,_⟩ := (adaptive_model ht).lower r ⟨_,hr,le_rfl,le_rfl⟩
      exact (sum_nonneg fun i _ => (adaptive_charges ht).lo i).trans
        (hle.trans (le_max_left _ _))
    refine ⟨_,adaptive_cut (S:=∅) (a:=a) (c:=c) (b:=b) (by simp [Cut]) (by simp),?_⟩
    have h₂ : a+c-2*m = 0 := by linarith
    simp [worst,bill,delay,b,h₂]
  · constructor
    · intro r hr
      have h := static_ratio ht hr
      rw [mc_risks,h₀,worst] at h
      simp only [sum_const,card_univ,nsmul_eq_mul] at h
      linarith [le_max_left ((Fintype.card I : ℝ)*(m-a)) 0]
    have hA := (static_model ht).upper ∅ (by simp [Cut])
    have hB := (static_model ht).upper univ (by simp [Cut])
    refine ⟨_,.blend (1/2) (by norm_num) (by norm_num) (.pure hA) (.pure hB),?_⟩
    norm_num [worst,mix,bill,h₀,h₁]
    ring

end Queue
