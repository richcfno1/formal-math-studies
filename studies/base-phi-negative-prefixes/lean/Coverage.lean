import Trace

noncomputable section
namespace Phi
open scoped Classical goldenRatio
open Real
local notation "τ" => (-ψ)


variable {x y z t u v : ℝ}


theorem Expansion.next {N : ℤ} (hn : 2≤N) (hexp : Expansion N x) :
    ∃ z, Expansion (N+1) z := by
  obtain ⟨hl,hu,y,h,_,_,_⟩ := hexp.info
  obtain ⟨hy,ha⟩ := (trace_criterion h hl hu).mp ⟨hn,hexp⟩
  rcases lt_or_ge x τ with h0|h0
  · by_cases he : N=tr x y+1
    · have ht := (h.add Twin.one).sub Twin.tau
      have htr : tr (x+1-τ) (y+1- -φ) = tr x y+3 := by
        have : (tr (x+1-τ) (y+1- -φ):ℝ)=(tr x y:ℝ)+3 := by
          linarith [ht.tr_eq,h.tr_eq,sum_id]
        exact_mod_cast this
      refine ⟨_,((trace_criterion ht (by linarith [tau_lt]) (by linarith)).mpr
        ⟨by linarith [goldenRatio_pos],Or.inl ?_⟩).2⟩
      omega
    exact ⟨x,((trace_criterion h hl hu).mpr
      ⟨hy,Or.inr ⟨h0,by unfold Around at ha;omega⟩⟩).2⟩
  have ht := h.sub Twin.tau
  have htr : tr (x-τ) (y- -φ) = tr x y+1 := by
    have : (tr (x-τ) (y- -φ):ℝ)=(tr x y:ℝ)+1 := by
      linarith [ht.tr_eq,h.tr_eq,sum_id]
    exact_mod_cast this
  refine ⟨_,((trace_criterion ht (by linarith) (by linarith [tau_pos])).mpr
    ⟨by linarith [goldenRatio_pos],Or.inl ?_⟩).2⟩
  have := ha.resolve_right (fun f => h0.not_gt f.1)
  omega

theorem expansion_exists (N : ℤ) (h : 1≤N) : ∃ x, Expansion N x := by
  rcases h.eq_or_lt with rfl|h
  · exact ⟨0,unit_only.mpr rfl⟩
  have hn : 2≤N := h
  obtain ⟨n,rfl⟩ := show ∃ n : ℕ,N=2+n from ⟨(N-2).toNat,by omega⟩
  clear * - n
  induction n with
  | zero =>
    simp only [Nat.cast_zero,add_zero]
    have ht := Twin.tau.pow 2
    refine ⟨_,((trace_criterion ht (sq_nonneg _) (by linarith [tau_sq,tau_pos])).mpr
      ⟨by rw [neg_sq];exact sq_pos_of_pos goldenRatio_pos,Or.inl ?_⟩).2⟩
    have : (tr (τ^2) ((-φ)^2):ℝ)=3 := by
      linarith [ht.tr_eq,neg_sq φ,tau_sq,goldenRatio_sq,sum_id]
    have : tr (τ^2) ((-φ)^2)=3 := by exact_mod_cast this
    omega
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    rw [Nat.cast_succ,← add_assoc]
    exact hx.next (by omega)

theorem unique_tail (N : ℤ) (h : 1≤N) : ∃! x, Expansion N x := by
  obtain ⟨x,hx⟩ := expansion_exists N h
  exact ⟨x,hx,fun _ h => h.unique hx⟩

end Phi
