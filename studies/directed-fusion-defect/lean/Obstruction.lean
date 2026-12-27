import EdgeLoss

noncomputable section
namespace Fusion
variable {ι : Type*}

variable [Fintype ι] (M : Mass ι) (A B : Band ι) (E : Noise ι)

def deficit (i j : ι) :=
  (A.hi.w i j + A.hi.w j i) * E.radius B M i j

variable {G H : Graph ι} {x y : ι → ℝ} {q : Flow ι}

theorem loss_bound (hg : A.admits G) (hh : B.admits H) (hq : G.tight q x)
    (hn : E.near x y) (i j : ι) :
    loss G i j q (prox M H y) ≤ deficit M A B E i j := by
  have h₀ : 0 ≤ deficit M A B E i j := mul_nonneg
    (add_nonneg (A.hi.pos i j) (A.hi.pos j i)) (le_max_right ..)
  by_cases he : i = j
  · rw [show loss G i j q (prox M H y) = 0 by simp [loss,he]]
    exact h₀
  rcases le_or_gt (x i) (x j) with h|h
  · exact (tie_loss G i j hq.1 (prox M H y)).2.trans
      (mul_le_mul (add_le_add (hg.2 i j) (hg.2 j i)) (E.upper B M i j he hh hn h)
        (le_max_right ..) (add_nonneg (A.hi.pos i j) (A.hi.pos j i)))
  rw [show loss G i j q (prox M H y) = 0 by simp [loss,(hq.2 i j h).1,(hq.2 i j h).2]]
  exact h₀

def observed (i j : ι) (v : ℝ) :=
  ∃ G H u z w r, A.admits G ∧ B.admits H ∧ KKT M G u z r ∧
    E.near z w ∧ loss G i j r (prox M H w) = v

theorem sharp_loss {i j : ι} (hne : i ≠ j) :
    IsGreatest {v | observed M A B E i j v} (deficit M A B E i j) := by
  constructor
  · obtain ⟨z,w,hz,he,h⟩ := E.attain B M i j hne
    refine ⟨A.hi,B.hostile i j,_,z,w,priority A.hi z j,⟨A.ordered,le_rfl⟩,
      B.member i j,⟨priority_tight _ _ _,rfl⟩,hz,?_⟩
    rw [loss_attain _ _ _ _ hne he,deficit,← h]
    rfl
  rintro _ ⟨_,_,_,_,_,_,hg,hh,hq,hn,rfl⟩
  exact loss_bound M A B E hg hh hq.1 hn i j

theorem total_bound (hg : A.admits G) (hh : B.admits H) (hq : G.tight q x)
    (hn : E.near x y) :
    G.slack (prox M H y) q ≤ ∑ i, ∑ j, deficit M A B E i j := by
  rw [loss_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    loss_bound M A B E hg hh hq hn i j

def secure :=
  ∀ F, A.admits F → ∀ D, B.admits D → ∀ z w r, F.tight r z →
    E.near z w → F.tight r (prox M D w)

theorem secure_iff : secure M A B E ↔ ∀ i j, edge A.hi i j →
    E.e i + E.e j ≤ margin M (B.hostile i j) i j := by
  constructor
  · intro h i j he
    obtain ⟨G,H,u,z,w,r,hg,hh,hk,hn,hv⟩ := (sharp_loss M A B E he.1).1
    rw [aligned G _ i j (h G hg H hh z w r hk.1 hn)] at hv
    have hz := (mul_eq_zero.mp hv.symm).resolve_left he.2.ne'
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq hz)
  intro checks G hg H hh z w r hr hn
  apply retain hr
  intro i j he hj
  have eu : edge A.hi i j :=
    ⟨he.1,he.2.trans_le (add_le_add (hg.2 i j) (hg.2 j i))⟩
  have h := (checks i j eu).trans (B.worst i j M he.1 hh)
  linarith only [h,one_side M H i j w hj,hj,(abs_le.mp (hn i)).2,(abs_le.mp (hn j)).1]

end Fusion
