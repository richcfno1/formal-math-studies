import Compatible

noncomputable section
namespace Fusion
variable {ι : Type*}

theorem graph_ext {A B : Graph ι} (h : ∀ i j, A.w i j = B.w i j) : A = B := by
  cases A
  cases B
  congr 1
  exact funext fun i => funext (h i)

theorem plus_zero (G : Graph ι) : G + 0 = G :=
  graph_ext fun i j => add_zero (G.w i j)

theorem zero_plus (G : Graph ι) : 0 + G = G :=
  graph_ext fun i j => zero_add (G.w i j)

variable [Fintype ι] (M : Mass ι)

def aggregate : List (Graph ι) → Graph ι
  | [] => 0
  | G::L => G + aggregate L

def run : List (Graph ι) → (ι → ℝ) → (ι → ℝ)
  | [], y => y
  | G::L,y => run L (prox M G y)

def certified : List (Graph ι) → Prop
  | [] => True
  | G::L => safe M G (aggregate L) ∧ certified L

def exactRun (L : List (Graph ι)) := ∀ y, prox M (aggregate L) y = run M L y

theorem lift (L : List (Graph ι)) (y : ι → ℝ) :
    ∃ q, (aggregate L).box q ∧ y = shift M (run M L y) q := by
  induction L generalizing y with
  | nil => exact ⟨0,⟨le_rfl,le_rfl⟩,by funext i; simp [run,shift,divg]⟩
  | cons G L ih =>
    obtain ⟨q,hq⟩ := optimal_flow M G y
    obtain ⟨r,hr,he⟩ := ih (prox M G y)
    refine ⟨q+r,overlay G _ q r hq.1.1 hr,?_⟩
    rw [run,← chain_shift,← he,← hq.2]

theorem peel (G : Graph ι) (L : List (Graph ι)) (y : ι → ℝ) {q : Flow ι}
    (h : KKT M G y (prox M G y) q) :
    prox M (aggregate (G::L)) y = run M (G::L) y ↔
      G.tight q (run M L (prox M G y)) ∧
      prox M (aggregate L) (prox M G y) = run M L (prox M G y) := by
  obtain ⟨r,hr,he⟩ := lift M L (prox M G y)
  have b := joint_iff G (aggregate L) q r (run M L (prox M G y)) M h.1.1 hr
  rw [← he,← h.2] at b
  exact b

theorem suffix (G : Graph ι) (L : List (Graph ι))
    (h : exactRun M (G::L)) : exactRun M L := by
  intro x
  obtain ⟨y,rfl⟩ := onto M G x
  obtain ⟨q,hq⟩ := optimal_flow M G y
  exact ((peel M G L y hq).mp (h y)).2

theorem split (G : Graph ι) (L : List (Graph ι)) :
    exactRun M (G::L) ↔ safe M G (aggregate L) ∧ exactRun M L := by
  rw [← pair_iff]
  constructor
  · intro h
    have hs := suffix M G L h
    exact ⟨fun y => (h y).trans (hs _).symm,hs⟩
  rintro ⟨a,b⟩ y
  exact (a y).trans (b _)

/-- Every layer is tested against the summed capacities of its full suffix. -/
theorem cascade (L : List (Graph ι)) : exactRun M L ↔ certified M L := by
  induction L with
  | nil => exact iff_true_intro (base M)
  | cons G L ih => rw [split,certified,ih]

theorem three (A B C : Graph ι) : exactRun M [A,B,C] ↔ safe M A (B+C) ∧ safe M B C := by
  have h : aggregate [C] = C := by
    simp only [aggregate,plus_zero]
  rw [split,split,show aggregate [B,C] = B+C by rw [aggregate,h],h]
  have he : exactRun M [C] := by
    intro x
    rw [h]
    rfl
  simp only [he,and_true]

end Fusion
