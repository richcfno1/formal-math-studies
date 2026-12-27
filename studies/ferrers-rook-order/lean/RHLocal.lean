import RHPairing
import RHFinal

/-! # Strictness from the support of the last move -/

namespace Rook
open Finset
noncomputable section
variable {n : ℕ} {b c : Board n} {f : ℕ → ℝ}

def FlatAt (c : Board n) (f : ℕ → ℝ) :=
  ∀ j, Reach c j → Reach c (j+2) → second f j = 0

def square (i : ℕ) : ℝ := (i:ℝ)^2

theorem second_square (j : ℕ) : second square j = 2 := by
  simp [second,square]
  ring

theorem square_score (b : Board n) :
    score b (second square) = 2 * n.factorial := by
  simp [score,second_square,Fintype.card_perm,mul_comm]

theorem reach_mono (hb : Ferrers b) (ho : Wider (roots b) (roots c)) {i : ℕ}
    (hr : Reach b i) : Reach c i := by
  have h := reach_fits hb hr
  refine fits_reach ⟨h.1,fun x hx => ?_⟩
  have hzero : put (roots b) ((i:ℤ)+1-n) = 0 :=
    (put_zero _ _).mpr fun y hy => by have := h.2 y hy; omega
  have hn (L : Multiset ℤ) (t : ℤ) : 0 ≤ put L t ∧ 0 ≤ call L t := by
    constructor <;> apply Multiset.sum_nonneg <;> intro _ hy <;>
      obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp hy <;> exact le_max_right _ _
  have hz : put (roots c) ((i:ℤ)+1-n) = 0 :=
    le_antisymm ((ho.2.2 _).trans_eq hzero) (hn _ _).1
  have hr' := (put_zero _ _).mp hz x hx
  have htop := (call_zero (roots b) i).mpr fun y hy => (h.2 y hy).1
  have he := put_call (roots c) i
  have he' := put_call (roots b) i
  rw [ho.1,ho.2.1,htop] at he'
  have ht := ho.2.2 i
  have := (hn (roots c) i).2
  have hx' := (call_zero _ _).mp (show call (roots c) i = 0 by omega) x hx
  omega

theorem flat_mono (hb : Ferrers b) (ho : Wider (roots b) (roots c)) (hf : FlatAt c f) :
    FlatAt b f :=
  fun _ hl hu => hf _ (reach_mono hb ho hl) (reach_mono hb ho hu)

theorem local_interval {C : Board (n+2)} {W : Board n} {x y : ℤ}
    (hc : Ferrers C) (hw : Ferrers W) (he : roots C = x ::ₘ y ::ₘ roots W)
    (hx : x ∈ roots W) (hy : y ∈ roots W) (j : ℕ) :
    Reach W j ↔ Reach C j ∧ Reach C (j+2) := by
  rw [support hw,support hc,support hc,he]
  have hs (t : ℤ) : t ∈ x ::ₘ y ::ₘ roots W ↔ t ∈ roots W := by
    simp only [Multiset.mem_cons]
    exact ⟨fun h => by rcases h with rfl | rfl | h <;> assumption, fun h => .inr (.inr h)⟩
  simp only [Fits,hs]
  constructor
  · rintro ⟨h,hf⟩
    exact ⟨⟨by omega,fun t ht => by have := hf t ht; omega⟩,
      ⟨by omega,fun t ht => by have := hf t ht; omega⟩⟩
  rintro ⟨⟨_,hl⟩,hu,hf⟩
  exact ⟨by omega,fun t ht => by have := hl t ht; have := hf t ht; omega⟩

theorem local_comparison (hb : Ferrers b) (hc : Ferrers c)
    (hs : Shift (roots b) (roots c)) (hf : ConvexCost f) :
    score b f ≤ score c f ∧ (score b f = score c f ↔ FlatAt c f) ∧
    score c square - score b square =
      ((n-2).factorial:ℝ) * ((energy (roots b):ℝ) - energy (roots c)) := by
  obtain ⟨x,y,V,hxy,hv,he,hg⟩ := hs
  have hn : n = V.card+2 := by simpa [he] using (roots_card b).symm
  generalize hz : V.card = m at hn
  subst n
  obtain ⟨W,hw,rfl'⟩ := realization hv hz
  rw [← rfl'] at he hg
  have hi := valid_roots hb
  rw [he] at hi
  have hm := inside hi hxy
  have hp := local_interval hc hw hg hm.1 hm.2
  have hd := local_law b c W hb hc hw he hg f
  have hpos : 0 < (y:ℝ)-x-1 := by
    have h' : (x:ℝ)+1 < y := by exact_mod_cast hxy
    linarith
  have hn : 0 ≤ score W (second f) := sum_nonneg fun _ _ => hf _
  refine ⟨sub_nonneg.mp (hd.symm ▸ mul_nonneg hpos.le hn),⟨fun e j hl hu => ?_,fun heq => ?_⟩,?_⟩
  · have heq := (mul_eq_zero.mp (hd.symm.trans (sub_eq_zero.mpr e.symm))).resolve_left hpos.ne'
    obtain ⟨σ,rfl⟩ := (hp j).mpr ⟨hl,hu⟩
    exact (sum_eq_zero_iff_of_nonneg (fun σ _ => hf (hits W σ))).mp heq σ (mem_univ _)
  · have hz : score W (second f) = 0 := by
      refine sum_eq_zero fun σ _ => ?_
      have := (hp _).mp ⟨σ,rfl⟩
      exact heq _ this.1 this.2
    rw [hz,mul_zero] at hd
    exact (sub_eq_zero.mp hd).symm
  · rw [local_law b c W hb hc hw he hg square, square_score, he, hg,Nat.add_sub_cancel]
    simp only [energy,Multiset.map_cons,Multiset.sum_cons,
      Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_one]
    ring

end
end Rook
