import Tail

noncomputable section
namespace Phi
open scoped Classical goldenRatio
open Real
local notation "τ" => (-ψ)


variable {x y z t u v : ℝ}


variable {N : ℤ}

def tr (x y : ℝ) : ℤ := ⌊x+y⌋

theorem Twin.tr_eq (h : Twin x y) : (tr x y:ℝ) = x+y := by
  obtain ⟨a,ha⟩ := h.trace
  rw [tr,ha,Int.floor_intCast]

/-- The central integer or one of its two neighbors, under the digit constraint. -/
def Around (low : Prop) (A N : ℤ) := N=A-1 ∨ low ∧ (N=A ∨ N=A+1)

theorem Expansion.info (h : Expansion N x) : 0≤x ∧ x<1 ∧
    ∃ y, Twin x y ∧ -1<(N:ℝ)-y ∧ (N:ℝ)-y<φ ∧ (τ≤x → (N:ℝ)-y<τ) := by
  obtain ⟨X,Y,h,he,hx,hu,_,hb⟩ := h
  obtain ⟨ht,_,hl,hy⟩ := h.bounds
  have he' : (N:ℝ)-X = x := by linarith
  have ht' := (Twin.int N).sub ht
  rw [he'] at ht'
  exact ⟨hx,hu,_,ht',by linarith,by linarith,fun h => by
    linarith [(head0_iff.mp (hb h)).2]⟩

theorem trace_criterion (h : Twin x y) (hx : 0≤x) (hu : x<1) :
    (2≤N ∧ Expansion N x) ↔ 0<y ∧ Around (x<τ) (tr x y) N := by
  have he := h.tr_eq
  constructor
  · rintro ⟨hn,hE⟩
    obtain ⟨z,hz,hl,hh,hb⟩ := hE.info.2.2
    rw [hz.unique h] at hl hh hb
    have hn' : (2:ℝ) ≤ N := by exact_mod_cast hn
    refine ⟨by linarith [goldenRatio_lt_two],?_⟩
    have h1 : tr x y-2<N := by
      have : ((tr x y:ℝ)-2)<N := by linarith
      exact_mod_cast this
    have h2 : N<tr x y+2 := by
      have : (N:ℝ)<(tr x y:ℝ)+2 := by linarith [goldenRatio_lt_two]
      exact_mod_cast this
    unfold Around
    by_cases hi : x<τ
    · exact or_iff_not_imp_left.mpr (fun h => ⟨hi,by omega⟩)
    have hb' := hb (le_of_not_gt hi)
    have : N<tr x y := by
      have : (N:ℝ)<(tr x y:ℝ) := by linarith
      exact_mod_cast this
    omega
  rintro ⟨hy,hn⟩
  have hx' : 0<x := hx.lt_of_ne (fun hz => hy.ne' (h.eq_zero hz.symm))
  have hy' : φ^2≤y := (h.dichotomy hx' hu).resolve_right (by linarith [goldenRatio_pos])
  have h3 : 2<tr x y := by
    have : (2:ℝ)<tr x y := by linarith [goldenRatio_sq,one_lt_goldenRatio]
    exact_mod_cast this
  have h2 : 2≤N := by unfold Around at hn;omega
  have hN : (2:ℝ)≤N := by exact_mod_cast h2
  have hh : -1<(N:ℝ)-y ∧ (N:ℝ)-y<φ ∧ (τ≤x→(N:ℝ)-y<τ) := by
    rcases hn with rfl | ⟨hi,rfl|rfl⟩ <;> push_cast <;>
      refine ⟨by linarith,by linarith [sum_id,one_lt_goldenRatio],fun h => by linarith [tau_pos]⟩
  have hHead := head_iff.mpr ⟨(Twin.int N).sub h,by linarith,hh.1,hh.2.1⟩
  exact ⟨h2,_,_,hHead,by ring,hx,hu,twin_ends h hx hu,
    fun h => head0_iff.mpr ⟨hHead,hh.2.2 h⟩⟩

theorem Expansion.not_lt (h : Expansion N x) (g : Expansion N z) : ¬x<z := by
  intro hl
  obtain ⟨hx,_,y,hy,h1,h2,_⟩ := h.info
  obtain ⟨_,hz,t,ht,g1,g2,b⟩ := g.info
  have d := ht.sub hy
  rcases d.dichotomy (sub_pos.mpr hl) (by linarith) with q|q
  · linarith [goldenRatio_sq]
  have h0 : z<τ := by by_contra! h0;linarith [b h0,sum_id]
  have hg : 0<ψ*(t-y) := mul_pos_of_neg_of_neg goldenConj_neg (by linarith [goldenRatio_pos])
  have hs := (Twin.phi.mul d).dichotomy (mul_pos goldenRatio_pos (sub_pos.mpr hl))
    (by nlinarith [goldenRatio_pos,phi_tau])
  rcases hs with h|h
  · have h3 := mul_lt_mul_of_neg_left (show -φ^2 < t-y by linarith [goldenRatio_sq]) goldenConj_neg
    have h4 : ψ*(-φ^2)=φ := by linear_combination -φ * goldenConj_mul_goldenRatio
    linarith [goldenRatio_sq]
  linarith [goldenRatio_pos]

theorem Expansion.unique (h : Expansion N x) (g : Expansion N z) : x=z :=
  le_antisymm (le_of_not_gt (g.not_lt h)) (le_of_not_gt (h.not_lt g))

theorem unit_only : Expansion 1 x ↔ x=0 := by
  have hE : Expansion 1 0 := by
    have := (Head.high Head.empty)
    simp at this
    exact ⟨1,1,this,by simp,le_rfl,by norm_num,⟨0,rfl⟩,by intro h;linarith [tau_pos]⟩
  exact ⟨fun h => h.unique hE,fun h => h.symm ▸ hE⟩

end Phi
