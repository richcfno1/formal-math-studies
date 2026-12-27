import Seeds
import Refine

/-! Compactness for jointly optimizing prices and the seed law. -/

namespace Trade
open Finset
noncomputable section

variable {m n i j k : ℕ} {p q : ℕ → ℝ} {R : ℝ}

def budgets (m : ℕ) : Set ℝ := {R | ∃ q, Grid m q ∧ Design m q R}
def best (m : ℕ) := sInf (budgets m)

abbrev Plan := ℝ × (ℕ → ℝ) × (ℕ → ℝ)

def closedPlans (m : ℕ) : Set Plan :=
  {x | Grid (m+1) x.2.1 ∧ Grid m x.2.2 ∧ Cuts m x.2.1 x.2.2 x.1}

def box (m : ℕ) :=
  Set.Icc (0 : Plan) (seedValue m,1,1) ∩ closedPlans m

theorem grid_closed (m : ℕ) {f : Plan → (ℕ → ℝ)} (hf : Continuous f) :
    IsClosed {x | Grid m (f x)} := by
  have h : {x | Grid m (f x)} =
      {x | f x 0 = 0 ∧ f x m = 1 ∧ ∀ i j, i ≤ j → j ≤ m → f x i ≤ f x j} := by
    ext x
    exact ⟨fun h => ⟨h.zero,h.one,fun _ _ => h.mono⟩,fun h => ⟨h.1,h.2.1,fun h1 h2 => h.2.2 _ _ h1 h2⟩⟩
  have he (i : ℕ) : Continuous fun x => f x i := (continuous_apply i).comp hf
  rw [h,Set.ofPred_and,Set.ofPred_and]
  refine (isClosed_eq (he _) continuous_const).inter ((isClosed_eq (he _) continuous_const).inter ?_)
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le (he i) (he j)

theorem box_compact (m : ℕ) : IsCompact (box m) := by
  apply isCompact_Icc.inter_right
  rw [closedPlans,Set.ofPred_and,Set.ofPred_and]
  refine (grid_closed _ continuous_snd.fst).inter ((grid_closed _ continuous_snd.snd).inter ?_)
  simp only [Cuts,Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le ?_ continuous_fst
  unfold miss
  fun_prop

def pad (m : ℕ) (q : ℕ → ℝ) (i : ℕ) := q (min i m)

theorem pad_grid (h : Grid m q) :
    Grid m (pad m q) ∧ (0 : ℕ → ℝ) ≤ pad m q ∧ pad m q ≤ (1 : ℕ → ℝ) := by
  refine ⟨⟨by simp [pad,h.zero],by simp [pad,h.one],?_⟩,fun _ => h.nonneg (min_le_right _ _),
    fun _ => h.le_one (min_le_right _ _)⟩
  exact fun hij _ => h.mono (min_le_min hij le_rfl) (min_le_right _ _)

theorem into_box (h : R ∈ budgets m) (hr : R ≤ seedValue m) :
    ∃ p q, (R,p,q) ∈ box m := by
  obtain ⟨q,hq,p,hp,hc⟩ := h
  obtain ⟨gp,hp0,hp1⟩ := pad_grid hp
  obtain ⟨gq,hq0,hq1⟩ := pad_grid hq
  refine ⟨_,_,⟨⟨hc.nonneg,hp0,hq0⟩,hr,hp1,hq1⟩,gp,gq,?_⟩
  intro i j hij hj
  simp only [miss,min_eq_left hj,min_eq_left (by omega : i ≤ m+1),
    min_eq_left (by omega : i ≤ m),min_eq_left (by omega : j-1 ≤ m)]
  exact hc.cuts hp hq i j hij hj

theorem seeds_member (hm : 0 < m) : seedValue m ∈ budgets m :=
  ⟨_,even_grid hm,(seed_optimal hm).1.1⟩

theorem minimum (hm : 0 < m) : IsLeast (budgets m) (best m) := by
  obtain ⟨p,q,h⟩ := into_box (seeds_member hm) le_rfl
  obtain ⟨x,hx,hmin⟩ := (box_compact m).exists_isMinOn ⟨(seedValue m,p,q),h⟩
    (continuous_fst.continuousOn)
  have hleast : IsLeast (budgets m) x.1 := by
    obtain ⟨hp,hq,hc⟩ := hx.2
    refine ⟨⟨_,hq,_,hp,hc.cap hp hq⟩,?_⟩
    intro R hr
    rcases le_total R (seedValue m) with hle|hle
    · obtain ⟨a,b,hb⟩ := into_box hr hle
      exact hmin (a := (R,a,b)) hb
    exact (hmin (a := (seedValue m,p,q)) h).trans hle
  rw [best,hleast.csInf_eq]
  exact hleast

theorem joint_barrier (hm : 0 < m) : barrier m ≤ best m := by
  obtain ⟨q,hq,h⟩ := (minimum hm).1
  exact price_barrier hq h

theorem joint_strict (hm : 3 ≤ m) : barrier m < best m := by
  obtain ⟨q,hq,h⟩ := (minimum (by omega : 0 < m)).1
  exact strict_barrier hm hq h

theorem joint_upper (hm : 0 < m) : best (m+8) ≤ barrier m :=
  (minimum (by omega : 0 < m+8)).2 ⟨_,refine_design hm⟩

end
end Trade
