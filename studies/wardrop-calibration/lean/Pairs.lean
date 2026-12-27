import Routing

/-!
# Exact two-link witnesses

The two perceived costs are one. This makes every feasible
comparison flow tie in the variational inequality.
-/
open Set
noncomputable section
namespace Wardrop
variable {I : Type*} {d : I → ℕ} {θ : I → ℝ} {β p : ℝ}

def parallel (m : ℝ) : Set (Bool → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ x true + x false = m}

def pair {α : Type*} (s t : α) (e : Bool) := if e then s else t

def Witness (d : I → ℕ) (θ : I → ℝ) (β : ℝ) : Prop :=
  ∃ m > 0, ∃ k : Bool → ℕ, ∃ q a x y : Bool → ℝ,
    Admitted d θ k q a ∧ Equilibrium (parallel m) k q a x ∧ y ∈ parallel m ∧
    0 < cost k a x ∧ cost k a y = β*cost k a x

def Ready (d : I → ℕ) (θ : I → ℝ) (p β x y : ℝ) : Prop :=
  ∃ k q a, Allowed d θ k q ∧ 0 < a ∧ 0 ≤ x ∧ 0 ≤ y ∧
    feedback k q a x = 1 ∧ tollGap k q a x y p β = 0

theorem active_ready (hc : Catalog d θ) (hs : Supports d θ p β)
    {i : I} (hi : Active d θ p β i) {x : ℝ} (hx : 0 < x) :
    Ready d θ p β x (x * touch (d i) (p*θ i)) := by
  have ht := hc.1 i
  have hp := mul_pos ht (pow_pos hx (d i))
  refine ⟨d i,θ i,1/(θ i*x^(d i)),allowed_self d θ i,one_div_pos.mpr hp,hx.le,
    mul_nonneg hx.le (touch_nonneg _ (mul_pos hs.1 ht).le),?_,?_⟩
  · unfold feedback
    rw [mul_comm (θ i),mul_assoc,div_mul_cancel₀ _ hp.ne']
  rw [gap_scale, show line (d i) (p*θ i) (touch (d i) (p*θ i)) = β from hi,sub_self,mul_zero]

theorem anchor_ready (hc : Catalog d θ) (β : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    Ready d θ 1 β 0 y := by
  obtain ⟨i,hd,ht⟩ := hc.2.2
  have hi := allowed_self d θ i
  rw [hd,ht] at hi
  exact ⟨0,1,1,hi,one_pos,le_rfl,hy,by simp [feedback],by simp [tollGap,feedback]⟩

theorem two_ready {x y u v : ℝ} (h₁ : Ready d θ p β x y) (h₂ : Ready d θ p β u v)
    (hx : 0 < x) (hm : y+v = x+u) : Witness d θ β := by
  obtain ⟨k,q,a,hk,ha,hx',hy,hq,hg⟩ := h₁
  obtain ⟨l,t,b,hl,hb,hu,hv,ht,hh⟩ := h₂
  let K := pair k l
  let Q := pair q t
  let A := pair a b
  let X := pair x u
  let Y := pair y v
  have heq : ∀ z ∈ parallel (x+u), vi K Q A X z = 0 := by
    intro z hz
    simp only [vi,Fintype.sum_bool,K,Q,A,X,pair,↓reduceIte,hq,ht,one_mul,Bool.false_eq_true]
    linarith only [hz.2]
  have hY : Y ∈ parallel (x+u) := ⟨fun e => by cases e; exact hv; exact hy,hm⟩
  refine ⟨x+u,add_pos_of_pos_of_nonneg hx hu,K,Q,A,X,Y,?_,
    ⟨⟨fun e => by cases e; exact hu; exact hx',rfl⟩,fun z hz => (heq z hz).ge⟩,hY,?_,?_⟩
  · intro e
    cases e
    · exact ⟨hl,hb.le⟩
    exact ⟨hk,ha.le⟩
  · rw [cost,Fintype.sum_bool]
    exact add_pos_of_pos_of_nonneg (mul_pos ha (pow_pos hx _)) (mul_nonneg hb.le (pow_nonneg hu _))
  have h := gap_sum K Q A X Y p β
  rw [Fintype.sum_bool,heq Y hY] at h
  change tollGap k q a x y p β + tollGap l t b u v p β = _ at h
  rw [hg,hh] at h
  linarith only [h]

theorem boundary_witness (hc : Catalog d θ) (hs : Supports d θ 1 β)
    {i : I} (hi : Active d θ 1 β i) (ht : touch (d i) (1*θ i) ≤ 1) : Witness d θ β := by
  have ha := active_ready hc hs hi one_pos
  have h := anchor_ready hc β (sub_nonneg.mpr ht)
  exact two_ready ha h one_pos (by ring)

theorem interior_witness (hc : Catalog d θ) (hs : Supports d θ p β) (hp : p < 1)
    {i j : I} (hi : Active d θ p β i) (hl : touch (d i) (p*θ i) ≤ 1)
    (hj : Active d θ p β j) (hu : 1 ≤ touch (d j) (p*θ j)) : Witness d θ β := by
  have hx := sub_pos.mpr (hu.lt_of_ne (active_strict hc hs hj hp).symm)
  have hy := sub_pos.mpr (hl.lt_of_ne (active_strict hc hs hi hp))
  exact two_ready (active_ready hc hs hi hx) (active_ready hc hs hj hy) hx (by ring)

theorem bracket_witness (hc : Catalog d θ) (hs : Supports d θ p β)
    (h : Bracket d θ p β) : Witness d θ β := by
  obtain ⟨⟨i,hi,hl⟩,hr⟩ := h
  rcases hs.2.1.eq_or_lt with rfl|hp
  · exact boundary_witness hc hs hi hl
  obtain ⟨j,hj,hu⟩ := hr.resolve_left hp.ne
  exact interior_witness hc hs hp hi hl hj hu

end Wardrop
