import Transfer
import Examples

/-!
# Fractional packings near truncated projective planes

All size parameters are natural numbers. Fractional weights and
capacities are real. Both ends of the sparse deletion profile occur
over a common finite field, with arbitrarily many deleted rows.
-/

namespace PlanePack
open Finset
noncomputable section

variable {D V : Type} [Fintype D] [DecidableEq V]
  {q : ℕ} {F G H : Finset (D → V)} {x y : D → V} {i j : D} {v : V}
  {w : (D → V) → ℝ} {d : ℝ}

variable {t : ℕ} {p : D → V}

def lower (q t : ℕ) : ℝ := q-t/(q:ℝ)
def upper (q t : ℕ) : ℝ := q-t/(q+1+(t:ℝ)*(t-1)/2-t)

/-- Unused capacity outside largest deleted fibers. -/
def leakage (F H : Finset (D → V)) (p : D → V) (w : (D → V) → ℝ) : ℝ :=
  ∑ i, ∑ v ∈ side F i, if deg H i v < top H p i then slack F (pad H w) i v else 0

theorem stability (hp : Plane q F) (hs : H ⊆ F) (hn : H.Nonempty)
    (hk : Peaks H p) (hw : Packing (F \ H) w) :
    leakage F H p w ≤ (total H p-H.card)*(value q H p-∑ x ∈ F \ H, w x) := by
  have hh := pad_hollow hw
  have he := penalty_identity hp hs hn hk hh
  rw [erase_total] at he
  rw [← he]
  refine sum_le_sum fun i _ => sum_le_sum fun v hv => ?_
  have hpos := (margin_load hp hh.1).1 i v hv
  split
  · rename_i h
    have hle : 1 ≤ top H p i - deg H i v := by
      unfold top deg at h ⊢
      rw [le_sub_iff_add_le]
      have hz : (slice H i v).card < (slice H i (p i)).card := by exact_mod_cast h
      exact_mod_cast (show 1+(slice H i v).card ≤ (slice H i (p i)).card by omega)
    exact le_mul_of_one_le_left hpos hle
  · exact mul_nonneg (sub_nonneg.mpr ((hk i).2 v)) hpos

omit [Fintype D] in
theorem exact_unique {a b : ℝ} (ha : Exact F a) (hb : Exact F b) : a=b := by
  obtain ⟨w,hw,he⟩ := ha.2
  obtain ⟨w',hw',he'⟩ := hb.2
  exact le_antisymm (he.symm.trans_le (hb.1 w hw)) (he'.symm.trans_le (ha.1 w' hw'))

theorem profile (hp : Plane q F) (hs : H ⊆ F) (hn : H.Nonempty)
    (hk : Peaks H p) (ha : Abundant H p) :
    Exact (F \ H) (value q H p) ∧
    lower q H.card ≤ value q H p ∧ value q H p ≤ upper q H.card ∧
    (Exact (F \ H) (lower q H.card) ↔ Flat H) ∧
    (Exact (F \ H) (upper q H.card) ↔ Sparse H) := by
  have he := deletion_exact hp hs hn hk ha
  refine ⟨he,low_weight hp.1 hs hn hk,high_weight hp.1 hs hn hk,?_,?_⟩
  · rw [lower,← uniform_size hp hs]
    exact uniform_iff hp hs
  · rw [upper,← high_weight_iff hp.1 hs hn hk]
    exact ⟨exact_unique he,fun hz => hz ▸ he⟩

/-- The alphabet can have any finite or infinite size. Active symbols,
completion and the deletion formula are conclusions. -/
theorem reconstruction [DecidableEq D] (ho : 2 ≤ q) (hd : Fintype.card D=q+1)
    (hl : Linear F) (hh : ¬Star F) (hc : F.card+t=q^2) (ht : 0<t) (hs : t^2<q) :
    (∃! G, Plane q G ∧ F ⊆ G) ∧
      ∃ G H p, Plane q G ∧ H ⊆ G ∧ F=G \ H ∧ H.card=t ∧ Peaks H p ∧
        Exact F (value q H p) ∧ lower q t ≤ value q H p ∧ value q H p ≤ upper q t ∧
        (Exact F (lower q t) ↔ Flat H) ∧ (Exact F (upper q t) ↔ Sparse H) := by
  have hf : Family q F := ⟨ho,hd,hl,degree_bound hd hl hh⟩
  have hu := completion hf hc hs
  obtain ⟨G,⟨hp,hg⟩,_⟩ := hu
  have he : (G \ F).card=t := by rw [card_sdiff_of_subset hg,hp.2];omega
  have hn := card_pos.mp (he.symm ▸ ht : 0 < (G \ F).card)
  obtain ⟨p,hk⟩ := peaks_exist hn
  have ha := abundant_small hp.1 sdiff_subset hn hk (by rw [he];omega)
  have hw := profile hp sdiff_subset hn hk ha
  have hback : G \ (G \ F) = F := by
    ext x
    simp only [mem_sdiff]
    constructor
    · rintro ⟨hx,hn⟩
      exact of_not_not (fun h => hn ⟨hx,h⟩)
    · exact fun hx => ⟨hg hx,fun h => h.2 hx⟩
  rw [hback,he] at hw
  exact ⟨completion hf hc hs,G,_,p,hp,sdiff_subset,hback.symm,he,hk,hw⟩

theorem isolated_top (hf : Family q F) (hw : Packing F w)
    (h : ((q:ℝ)-1)*(q-∑ x ∈ F, w x)<1) :
    Plane q F ∨ (F.card+1=q^2 ∧ Exact F (q - 1/(q:ℝ)) ∧ ∃! G, Plane q G ∧ F ⊆ G) := by
  have hu := size_cap hf
  by_cases he : F.card=q^2
  · exact Or.inl ⟨hf,he⟩
  have hh : F.card+1=q^2 := by
    by_contra hn
    exact h.not_ge (second_gap hf hw (by omega))
  have hs : 1^2<q := by have := hf.order;omega
  exact Or.inr ⟨hh,runner_up hf hh,completion hf hh hs⟩

theorem attain_both {K : Type} [Field K] [DecidableEq K] [Fintype K]
    (ht : 0<t) (hq : t^3 < Fintype.card K) :
    ∃ A B, A ⊆ net K ∧ B ⊆ net K ∧ A.card=t ∧ B.card=t ∧ Flat A ∧ Sparse B ∧
      Exact (net K \ A) (lower (Fintype.card K) t) ∧
      Exact (net K \ B) (upper (Fintype.card K) t) := by
  have h₁ : t^2 ≤ t^3 := Nat.pow_le_pow_right ht (by decide)
  have h₂ : t ≤ Fintype.card K := by nlinarith
  obtain ⟨A,ha,hc,hf⟩ := collinear_exists (net_plane K) h₂
  obtain ⟨B,hb,hd,hg⟩ := sparse_exists hq
  have hn : B.Nonempty := card_pos.mp (by omega)
  obtain ⟨p,hk⟩ := peaks_exist hn
  have hp := net_plane K
  have hr := profile hp hb hn hk (abundant_small hp.1 hb hn hk (by rw [hd];omega))
  refine ⟨A,B,ha,hb,hc,hd,hf,hg,?_,?_⟩
  · rw [lower,← hc,← uniform_size hp ha]
    exact (uniform_iff hp ha).mpr hf
  · rw [← hd]
    exact hr.2.2.2.2.mpr hg

/-- Arbitrarily large orders, for every fixed positive number of deletions. -/
theorem unbounded (t N : ℕ) (ht : 0<t) :
    ∃ (q : ℕ) (_h : Fact q.Prime), N < q ∧
      ∃ A B, A ⊆ net (ZMod q) ∧ B ⊆ net (ZMod q) ∧ A.card=t ∧ B.card=t ∧ Flat A ∧ Sparse B ∧
        Exact (net (ZMod q) \ A) (lower q t) ∧ Exact (net (ZMod q) \ B) (upper q t) := by
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (N+t^3+1)
  let _ : Fact q.Prime := ⟨hp⟩
  refine ⟨q,⟨hp⟩,by omega,?_⟩
  simpa only [ZMod.card] using attain_both (K := ZMod q) ht (by rw [ZMod.card]; omega)

end
end PlanePack
