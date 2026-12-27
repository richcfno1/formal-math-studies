import Sharpness

/-! Recovery of exterior values from at most d readings. -/
noncomputable section
open Polynomial Lagrange Finset
namespace Exterior

variable {d : ℕ} {x y : Fin d → ℝ} {z A B : ℝ} {h : ℝ → ℝ} {D : Finset ℝ}

/-- The d-th divided differences are bounded by A. -/
def Smooth (d : ℕ) (A : ℝ) (f : ℝ → ℝ) :=
  ∀ (x : Fin d → ℝ) (z : ℝ), StrictMono x → (∀ i, x i < z) →
    |f z - predict x f z| ≤ A * factor x z

def Valid (D : Finset ℝ) (h f y : ℝ → ℝ) := ∀ a ∈ D, |f a - y a| ≤ h a

/-- Every report has a certificate of at most d readings that fix the whole output.
Adaptive deterministic d-query algorithms satisfy this condition. -/
def Uses (D : Finset ℝ) (d : ℕ) (R : (ℝ → ℝ) → ℝ → ℝ) :=
  ∀ y, ∃ S : Finset ℝ, S ⊆ D ∧ S.card ≤ d ∧
    ∀ y', (∀ a ∈ S, y' a = y a) → R y' = R y

def Guarantee (D : Finset ℝ) (h : ℝ → ℝ) (d : ℕ) (A z : ℝ)
    (R : (ℝ → ℝ) → ℝ → ℝ) (r : ℝ) :=
  ∀ f y, Smooth d A f → Valid D h f y → |f z - R y z| ≤ r

inductive Tree (D : Finset ℝ) : ℕ → Type where
  | finish {n : ℕ} (out : ℝ → ℝ) : Tree D n
  | ask {n : ℕ} (a : ℝ) (ha : a ∈ D) (next : ℝ → Tree D n) : Tree D (n+1)

def run {n : ℕ} (T : Tree D n) (y : ℝ → ℝ) : ℝ → ℝ :=
  match T with
  | .finish out => out
  | .ask a _ next => run (next (y a)) y

theorem tree_uses {n : ℕ} (T : Tree D n) : Uses D n (run T) := by
  induction T with
  | finish out =>
    intro y
    exact ⟨∅,empty_subset _,by simp,fun _ _ => rfl⟩
  | ask a ha next ih =>
    intro y
    obtain ⟨S,hS,hn,he⟩ := ih (y a) y
    refine ⟨insert a S,insert_subset ha hS,(card_insert_le _ _).trans (Nat.succ_le_succ hn),?_⟩
    intro f hf
    rw [run,run,hf a (mem_insert_self _ _)]
    exact he f (fun b hb => hf b (mem_insert_of_mem hb))

theorem smooth_contact (h : ℝ → ℝ) (hA : 0 ≤ A) (hx : StrictMono x) :
    Smooth d A (fun z => eval z (contact h A x)) := by
  intro y z hy hz
  dsimp only
  rw [contact_at h A hx hy z,add_sub_cancel_right,abs_of_nonneg
    (mul_nonneg hA (factor_pos hz).le)]

theorem smooth_neg {f : ℝ → ℝ} (hf : Smooth d A f) : Smooth d A (fun t => -f t) := by
  intro y z hy hz
  simpa only [predict,neg_mul,sum_neg_distrib,neg_sub_neg,abs_sub_comm] using hf y z hy hz

theorem readout (hx : Design D x) : Uses D d (predict x) := by
  intro f
  refine ⟨univ.image x,image_subset_iff.mpr (fun i _ => hx.2 i),?_,?_⟩
  · simpa using (card_image_le (s:=univ) (f:=x))
  intro g he
  funext a
  refine sum_congr rfl fun i _ => ?_
  rw [he (x i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)]

theorem fixed_bound (h : ℝ → ℝ) (A : ℝ) (hx : Design D x) (hz : ExteriorTo D z) :
    Guarantee D h d A z (predict x) (radius h A x z) := by
  intro f y hf hy
  refine (abs_sub_le (f z) (predict x f z) (predict x y z)).trans
    (add_le_add (hf x z hx.1 (overlap hx hz)) ?_)
  rw [predict,predict,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (hy _ (hx.2 i)) (abs_nonneg _)

theorem local_lower (hh : ∀ a ∈ D, 0 ≤ h a) (ha : 0 ≤ A)
    (hx : Design D x) (hz : ExteriorTo D z)
    {R : (ℝ → ℝ) → ℝ → ℝ} {r : ℝ}
    (he : ∀ y, (∀ i, y (x i) = 0) → R y = R (fun _ => 0))
    (hr : Guarantee D h d A z R r) : radius h A x z ≤ r := by
  let f := fun a => eval a (contact h A x)
  let y := fun a => if a ∈ Set.range x then 0 else f a
  have hv : Valid D h f y := by
    intro a ha
    unfold y
    split
    next hm =>
      obtain ⟨i,rfl⟩ := hm
      rw [sub_zero,show f (x i) = _ from contact_node h A hx.1 i,abs_mul,signs_unit,one_mul,
        abs_of_nonneg (hh _ ha)]
    next => simpa using hh _ ha
  have hn : Valid D h (fun a => -f a) (fun a => -y a) := by
    intro a h
    rw [neg_sub_neg,abs_sub_comm]
    exact hv a h
  have hy (i : Fin d) : y (x i) = 0 := by simp [y]
  have h₁ := hr f y (smooth_contact h ha hx.1) hv
  have h₂ := hr _ _ (smooth_neg (smooth_contact h ha hx.1)) hn
  rw [he y hy] at h₁
  rw [he _ (fun i => by rw [hy,neg_zero])] at h₂
  have hf : f z = radius h A x z := contact_radius h A hx.1 (overlap hx hz)
  linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).1]

theorem adaptive_lower (hh : ∀ a ∈ D, 0 ≤ h a) (ha : 0 ≤ A)
    (hd : d ≤ D.card) {R : (ℝ → ℝ) → ℝ → ℝ} (hu : Uses D d R) :
    ∃ x : Fin d → ℝ, Design D x ∧
      ∀ u, ExteriorTo D u → ∀ r, Guarantee D h d A u R r → radius h A x u ≤ r := by
  obtain ⟨S,hs,hn,he⟩ := hu (fun _ => 0)
  obtain ⟨x,hx,hm⟩ := extend_design hd hs hn
  refine ⟨x,hx,fun u h₀ r hr => local_lower hh ha hx h₀ ?_ hr⟩
  intro y hy
  apply he
  intro a ha
  obtain ⟨i,rfl⟩ := hm _ ha
  exact hy i

theorem simultaneous (hh : ∀ a ∈ D, 0 ≤ h a) (ha : 0 ≤ A)
    (hd : d ≤ D.card) (hz : ExteriorTo D z) :
    ∃ x : Fin d → ℝ, Optimal D h A z x ∧ Uses D d (predict x) ∧
      ∀ u, ExteriorTo D u → Guarantee D h d A u (predict x) (radius h A x u) ∧
      ∀ R r, Uses D d R → Guarantee D h d A u R r → radius h A x u ≤ r := by
  obtain ⟨x,hx⟩ := best h A z hd
  refine ⟨x,hx,readout hx.1,fun u hu => ⟨fixed_bound h A hx.1 hu,?_⟩⟩
  intro R r hR hr
  obtain ⟨y,hy,hl⟩ := adaptive_lower hh ha hd hR
  exact ((universal hx hz hh ha hu).2 y hy).trans (hl u hu r hr)

theorem concrete (A : ℝ) (h : ℝ → ℝ) (h₀ : h 0 = 1) (h₁ : h 1 = 4) (h₂ : h 2 = 100) :
    radius h A ![0,1] 3 = 6*A + 14 ∧
    radius h A ![0,2] 3 = 3*A + 301/2 ∧
    radius h A ![1,2] 3 = 2*A + 204 := by
  have he : ({0,1} : Finset (Fin 2)).erase 1 = {0} := by decide
  norm_num [radius,he,factor,Fin.prod_univ_succ,Fin.sum_univ_succ,h₀,h₁,h₂,weight,
    Lagrange.basis,basisDivisor,eval_prod,Fin.univ_succ,Finset.prod_insert]
  constructor
  · ring
  constructor <;> ring

end Exterior
