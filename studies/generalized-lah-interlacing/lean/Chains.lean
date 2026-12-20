import Merge
noncomputable section
namespace Lah
open Polynomial Finset Filter
variable {n i j : ℕ} {u v w : ℕ → ℝ} {p q : ℝ[X]} {a b x y : ℝ}

variable {l : ℕ} {A B : ℕ → ℝ}

def chain (A : ℕ → ℝ) (p : ℝ[X]) : ℕ → ℝ[X]
| 0 => p
| k+1 => E (A k) (chain A p k)

theorem chain_run (h : Roots n p u) (hA : ∀ i < l, 0 < A i) :
    ∃ v, Roots n (chain A p l) v ∧ ∀ i < n, u i ≤ v i ∧ (0 < l → u i < v i) := by
  induction l with
  | zero => exact ⟨u,h,fun _ _ => ⟨le_rfl,by omega⟩⟩
  | succ k ih =>
    obtain ⟨v,hv,hu⟩ := ih (fun i hi => hA i (by omega))
    obtain ⟨t,ht,hv'⟩ := hv.shift (hA k (by omega))
    exact ⟨t,ht,fun i hi => by
      have he := (hu i hi).1.trans_lt (hv' i hi).1
      exact ⟨he.le,fun _ => he⟩⟩

theorem chain_le (h : Roots n p u) (g : Roots (n+1) q w)
    (hA : ∀ i < l, 0 < A i) (hB : ∀ i < l, A i ≤ B i) (hw : ∀ i < n, w i ≤ u i) :
    ∃ v t, Roots n (chain A p l) v ∧ Roots (n+1) (chain B q l) t ∧
      (∀ i < n, t i ≤ v i) ∧ (∀ i < n+1, w i ≤ t i ∧ (0 < l → w i < t i)) := by
  induction l with
  | zero => exact ⟨u,w,h,g,hw,fun _ _ => ⟨le_rfl,by omega⟩⟩
  | succ k ih =>
    obtain ⟨v,t,hv,ht,hle,ht'⟩ := ih (fun i hi => hA i (by omega)) (fun i hi => hB i (by omega))
    have ha := hA k (by omega)
    have hb := hB k (by omega)
    obtain ⟨x,hx,hvx⟩ := hv.shift ha
    obtain ⟨y,hy,hty⟩ := ht.shift (ha.trans_le hb)
    refine ⟨x,y,hx,hy,fun i hi => (compare_shift hv ht hx hy hvx hty hb hle hi).le,?_⟩
    intro i hi
    have he := (ht' i hi).1.trans_lt (hty i hi).1
    exact ⟨he.le,fun _ => he⟩

theorem Roots.unique (h : Roots n p u) (g : Roots n p v) : ∀ i < n, u i = v i := by
  have aux {u v : ℕ → ℝ} (h : Roots n p u) (g : Roots n p v) (i : ℕ) (hi : i < n) :
      ∃ j < n, u i = v j := by
    have he := h.eval hi
    obtain ⟨c,hc,hg⟩ := g.repr
    rw [hg,factors,eval_mul,eval_C,eval_prod] at he
    obtain ⟨j,hj,he⟩ := prod_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hc.ne')
    exact ⟨j,mem_range.mp hj,by simpa [sub_eq_zero] using he⟩
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨j,hj,hj'⟩ := aux h g _ hi
    obtain ⟨k,hk,hk'⟩ := aux g h _ hi
    have h₁ : i ≤ j := by
      by_contra! hl
      have hx := h.inc j i hl hi.le
      rw [ih j hl hj,hj'] at hx
      exact lt_irrefl _ hx
    have h₂ : i ≤ k := by
      by_contra! hl
      have hx := g.inc k i hl hi.le
      rw [← ih k hl hk,hk'] at hx
      exact lt_irrefl _ hx
    exact le_antisymm ((h.mono h₂ hk.le).trans hk'.symm.le)
      ((g.mono h₁ hj.le).trans hj'.symm.le)

theorem Roots.scale (h : Roots n p u) (ha : 0 < a) : Roots n (C a*p) u := by
  obtain ⟨c,hc,rfl⟩ := h.repr
  exact ⟨h.toNodes,a*c,mul_pos ha hc,by rw [map_mul,mul_assoc]⟩

theorem propagation (h : Roots n p u) (hv : Roots n (chain A p l) v) (hs : Shifts n u v)
    (hl : 0 < l) (ha : 0 < a) (hA : ∀ i < l, 0 < A i) (hB : ∀ i < l, A i ≤ B i) :
    let R := X*p + C a * chain A p l
    ∃ w t, Roots (n+1) R w ∧ Roots (n+1) (chain B R l) t ∧
      Shifts (n+1) w t ∧ ∀ i < n, w i < u i ∧ u i < w (i+1) := by
  obtain ⟨w,hw,h₁,h₂⟩ := merge h (hv.scale ha) hs
  obtain ⟨v',t,hv',ht,h₃,h₄⟩ := chain_le h hw hA hB (fun i hi => (h₁ _ hi.le).le)
  refine ⟨w,t,hw,ht,?_,fun i hi => ⟨h₁ _ hi.le,(hs i hi).1.trans (h₂ _ hi)⟩⟩
  intro i hi
  refine ⟨(h₄ i hi).2 hl,?_⟩
  rcases (show i ≤ n by omega).eq_or_lt with rfl|h'
  · rw [hw.top]
    exact ht.neg hi
  exact (h₃ _ h').trans_lt ((hv'.unique hv _ h').trans_lt (h₂ _ h'))

end Lah
