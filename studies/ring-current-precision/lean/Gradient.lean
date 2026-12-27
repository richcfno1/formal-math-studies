import Walk

/-! On a single cycle all unit winding observables differ by a coboundary. -/
open Finset Real
noncomputable section
namespace RingFlow
variable {ι : Type} [Fintype ι] [Nonempty ι]

def Cycle (P : Profile ι) := ∀ i j, ∃ n : ℕ, P.s^[n] i = j
def change (P : Profile ι) (d g : ι → ℝ) (i : ι) := d i + g (P.s i) - g i
def pinned (P : Profile ι) (a : ι) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun g i := g (P.s i) - g i + g a
  map_add' f g := by ext;simp;ring
  map_smul' c f := by ext;simp;ring

variable {P : Profile ι} {B : Rates ι} {d e : ι → ℝ}
omit [Nonempty ι] in
theorem pinned_sum (P : Profile ι) (a : ι) (g : ι → ℝ) :
    ∑ i, pinned P a g i = (Fintype.card ι : ℝ) * g a := by
  change ∑ i, (g (P.s i)-g i+g a) = _
  rw [sum_add_distrib,sum_sub_distrib,Equiv.sum_comp,sub_self,zero_add,
    sum_const,card_univ,nsmul_eq_mul]

theorem pinned_inj (h : Cycle P) (a : ι) : Function.Injective (pinned P a) := by
  intro f g he
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  have ha : f a = g a := by
    apply mul_left_cancel₀ hn.ne'
    rw [← pinned_sum P a f,← pinned_sum P a g,he]
  have hm (n : ℕ) : f (P.s^[n] a) = g (P.s^[n] a) := by
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hh := congrFun he (P.s^[n] a)
      change f (P.s (P.s^[n] a))-f (P.s^[n] a)+f a =
        g (P.s (P.s^[n] a))-g (P.s^[n] a)+g a at hh
      linarith
  funext j
  obtain ⟨n,rfl⟩ := h a j
  exact hm n

theorem gradient (h : Cycle P) (hd : ∑ i, d i = 1) (he : ∑ i, e i = 1) :
    ∃ g, e = change P d g := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  obtain ⟨g,hg⟩ := LinearMap.surjective_of_injective (pinned_inj h a) (fun i => e i-d i)
  have ha := pinned_sum P a g
  rw [hg,sum_sub_distrib,he,hd,sub_self] at ha
  have ha' := (mul_eq_zero.mp ha.symm).resolve_left
    (show (Fintype.card ι : ℝ) ≠ 0 by positivity)
  refine ⟨g,?_⟩
  funext i
  have hc := congrFun hg i
  change g (P.s i)-g i+g a = e i-d i at hc
  unfold change
  linarith

omit [Nonempty ι] in
theorem telescope (C : Clock P B) (d g : ι → ℝ) (n : ℕ) (F : Test ι) :
    paths C (change P d g) n F =
      paths C d n (fun i j x => F i j (x+g j-g i)) := by
  induction n generalizing F with
  | zero => simp [paths]
  | succ n ih =>
    rw [paths,paths,ih]
    congr 1
    funext i j x
    unfold advance change
    rw [Equiv.apply_symm_apply]
    ring_nf
end RingFlow
