import Modulus

/-! Near-optimal designs cannot approach a collision of uncertainty intervals. -/

noncomputable section
namespace Stencil
open Set

variable {I : Type*} [LinearOrder I] {q L δ : ℝ} {x : Nodes I} {h : I}

def Safe (q L δ : ℝ) (h : I) : Set (Nodes I) :=
  Icc (fun _ => L) (fun _ => 1) ∩
  ({x | x h = L} ∩ ⋂ i : I, ⋂ j : I, ⋂ (_ : i < j), {x | x i + δ ≤ q*x j})

theorem compact_safe (q L δ : ℝ) (h : I) : IsCompact (Safe q L δ h) := by
  unfold Safe
  apply IsCompact.inter_right isCompact_Icc
  apply IsClosed.inter (isClosed_eq (continuous_apply h) continuous_const)
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  apply isClosed_iInter
  intro _
  exact isClosed_le ((continuous_apply i).add continuous_const)
    (continuous_const.mul (continuous_apply j))

theorem safe_design (hd : 0 < δ) : Safe q L δ h ⊆ Design q L h := by
  rintro x ⟨⟨hl,hu⟩,hh,hg⟩
  refine ⟨hh,fun i => ⟨hl i,hu i⟩,?_⟩
  intro i j hij
  have hv : x i+δ ≤ q*x j :=
    mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hg i) j) hij
  linarith

variable [Fintype I] {k : ℕ}

theorem margin (hq : RangeOK q) (hL : 0 < L) (hx : x ∈ Design q L h)
    (hk : k < Fintype.card I) {i j : I} (hij : i < j) :
    (q*L)^(Fintype.card I-(k+1)) ≤ worst k q x * (q*x j-x i) := by
  let e (a : I) := decide (a = j)
  let z := realize x (corner q e)
  have hg : Grid z := physical hq hL hx (corner_mem hq e)
  have hm (a : I) : q*L ≤ z a :=
    mul_le_mul ((corner_mem hq e).1 a) (hx.2.1 a).1 hL.le
      (hq.1.le.trans ((corner_mem hq e).1 a))
  have he : q*x j-x i = gap z i j := by
    rw [gap,abs_of_neg (sub_neg.mpr (hg.1 hij))]
    simp only [z,realize,corner,e,decide_eq_true_eq,ite_true,ite_eq_right hij.ne,one_mul]
    ring
  rw [he]
  exact (spacing_cost hg hk hm (mul_pos hq.1 hL) hij.ne).trans
    (mul_le_mul_of_nonneg_right (corner_cost k q x e) (gap_pos hg hij.ne).le)

theorem cost_safe (hq : RangeOK q) (hL : 0 < L) (hx : x ∈ Design q L h)
    (hk : k < Fintype.card I) {M : ℝ} (hm : 0 < M) (hr : worst k q x ≤ M) :
    x ∈ Safe q L ((q*L)^(Fintype.card I-(k+1))/M) h := by
  refine ⟨⟨fun i => (hx.2.1 i).1,fun i => (hx.2.1 i).2⟩,hx.1,
    mem_iInter.mpr fun i => mem_iInter.mpr fun j => mem_iInter.mpr fun hij => ?_⟩
  have hv := (margin hq hL hx hk hij).trans
    (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (hx.2.2 i j hij).le))
  have he := (div_le_iff₀ hm).mpr (hv.trans_eq (mul_comm _ _))
  change x i + _ ≤ q*x j
  linarith only [he]

theorem optimum_exists (hq : RangeOK q) (hL : 0 < L) (hk : k < Fintype.card I)
    (hn : (Design q L h).Nonempty) : ∃ x, Optimal k q L h x := by
  obtain ⟨w,hw⟩ := hn
  let M := worst k q w + 1
  have hc : 0 ≤ worst k q w := by
    let e : I → Bool := fun _ => false
    have hg := physical hq hL hw (corner_mem hq e)
    exact ((row_nonneg hg h k).trans (le_cost hg h k)).trans (corner_cost k q w e)
  have hm : 0 < M := by unfold M; linarith
  let δ := (q*L)^(Fintype.card I-(k+1))/M
  have hd : 0 < δ := div_pos (pow_pos (mul_pos hq.1 hL) _) hm
  have hh : w ∈ Safe q L δ h := cost_safe hq hL hw hk hm (by unfold M; linarith)
  have ht := (continuous_worst hq hL h k).mono (safe_design hd)
  obtain ⟨x,hx,hopt⟩ := (compact_safe q L δ h).exists_isMinOn ⟨w,hh⟩ ht
  refine ⟨x,safe_design hd hx,?_⟩
  intro y hy
  rcases le_total (worst k q y) M with he|he
  · exact hopt (cost_safe hq hL hy hk hm he)
  exact (hopt hh).trans ((show worst k q w ≤ M by unfold M; linarith).trans he)

end Stencil
