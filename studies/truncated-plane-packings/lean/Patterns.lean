import Peaks
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! Two geometric patterns for deleted rows. A set on a single
line is flat. A set in which every pair has a different direction
has isolated collisions. -/

namespace PlanePack
open Finset
noncomputable section

variable {D V : Type} [Fintype D] [DecidableEq V]
  {q : ℕ} {F G H : Finset (D → V)} {x y : D → V} {i j : D} {v : V}
  {w : (D → V) → ℝ} {d : ℝ}

def DistinctPairs (H : Finset (D → V)) : Prop :=
  ∀ i : D, ∀ x ∈ H, ∀ y ∈ H, x≠y → x i=y i →
    ∀ a ∈ H, ∀ b ∈ H, a≠b → a i=b i → x=a ∨ x=b

omit [Fintype D] in
theorem pairs_sparse (hd : DistinctPairs H) : Sparse H := by
  classical
  intro i
  constructor
  · intro v
    unfold deg
    by_cases h : (slice H i v).card ≤ 1
    · exact_mod_cast (show (slice H i v).card ≤ 2 by omega)
    push Not at h
    obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp h
    have hsub : slice H i v ⊆ {a,b} := by
      intro x hx
      rw [mem_insert,mem_singleton]
      by_cases hn : x=a
      · exact Or.inl hn
      exact hd i x (slice_subset hx) a (slice_subset ha) hn
        ((mem_slice.mp hx).2.trans (mem_slice.mp ha).2.symm)
        a (slice_subset ha) b (slice_subset hb) hne
        ((mem_slice.mp ha).2.trans (mem_slice.mp hb).2.symm)
    exact_mod_cast (card_le_card hsub).trans card_le_two
  · intro v z hv hz
    unfold deg at hv hz
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp
      (show 1 < (slice H i v).card by exact_mod_cast hv)
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp
      (show 1 < (slice H i z).card by exact_mod_cast hz)
    have he := hd i x (slice_subset hx) y (slice_subset hy) hxy
      ((mem_slice.mp hx).2.trans (mem_slice.mp hy).2.symm)
      a (slice_subset ha) b (slice_subset hb) hab
      ((mem_slice.mp ha).2.trans (mem_slice.mp hb).2.symm)
    rcases he with rfl|rfl
    · exact (mem_slice.mp hx).2.symm.trans (mem_slice.mp ha).2
    · exact (mem_slice.mp hx).2.symm.trans (mem_slice.mp hb).2

theorem collinear_flat (hl : Linear F) (hs : H ⊆ F)
    (hh : ∀ x ∈ H, x i = v) : Flat H := by
  intro j z hz u hu
  by_cases he : i=j
  · subst j
    obtain ⟨x,hx,rfl⟩ := side_witness hz
    obtain ⟨y,hy,rfl⟩ := side_witness hu
    rw [hh x hx,hh y hy]
  · have hone (z) (hz : z ∈ side H j) : deg H j z = 1 := by
      refine le_antisymm ?_ (deg_pos hz)
      have h : (slice H j z).card ≤ 1 := by
        refine card_le_one.mpr ?_
        intro x hx y hy
        exact collision hl (hs (slice_subset hx)) (hs (slice_subset hy)) he
          ((hh _ (slice_subset hx)).trans (hh _ (slice_subset hy)).symm)
          ((mem_slice.mp hx).2.trans (mem_slice.mp hy).2.symm)
      unfold deg
      exact_mod_cast h
    rw [hone _ hz,hone _ hu]

theorem collinear_exists (hp : Plane q F) {t : ℕ} (ht : t ≤ q) :
    ∃ H ⊆ F, H.card = t ∧ Flat H := by
  obtain ⟨i⟩ := some_part hp.1
  have hn : 0 < (side F i).card := by rw [plane_side hp];have := hp.1.order;omega
  obtain ⟨v,hv⟩ := card_pos.mp hn
  have he := regular hp hv
  unfold deg at he
  have hh : (slice F i v).card=q := by exact_mod_cast he
  obtain ⟨G,hg,hc⟩ := exists_subset_card_eq (ht.trans_eq hh.symm)
  have hs : G ⊆ F := hg.trans slice_subset
  exact ⟨G,hs,hc,collinear_flat hp.1.one hs (i := i) (v := v)
    (fun _ hx => (mem_slice.mp (hg hx)).2)⟩

section Sidon

variable {K : Type} [Field K] [DecidableEq K] {S : Finset K}

/-- Only sums of two distinct elements are compared. -/
def Sidon (S : Finset K) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x≠y → ∀ a ∈ S, ∀ b ∈ S, a≠b → x+y=a+b → x=a ∨ x=b

def forbidden (S : Finset K) : Finset K :=
  (S ×ˢ (S ×ˢ S)).image fun p => p.1+p.2.1-p.2.2

theorem avoid {z : K} (hz : z ∉ forbidden S) {a b c : K}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : z ≠ a+b-c := by
  intro h
  apply hz
  exact mem_image.mpr ⟨(a,b,c),mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hc⟩⟩,h.symm⟩

theorem fresh {z : K} (hz : z ∉ forbidden S) : z ∉ S := by
  intro h
  exact avoid hz h h h (by ring)

theorem sidon_add (h : Sidon S) {z : K} (hz : z ∉ forbidden S) :
    Sidon (insert z S) := by
  intro x hx y hy hxy a ha b hb hab he
  rcases mem_insert.mp hx with hx|hx <;> rcases mem_insert.mp hy with hy|hy <;>
    rcases mem_insert.mp ha with ha|ha <;> rcases mem_insert.mp hb with hb|hb
  all_goals try exact Or.inl (hx.trans ha.symm)
  all_goals try exact Or.inr (hx.trans hb.symm)
  all_goals try exact (hxy (hx.trans hy.symm)).elim
  all_goals try exact (hab (ha.trans hb.symm)).elim
  · exact (avoid hz ha hb hy (by rw [← he,hx];ring)).elim
  · right
    rw [hy,ha,add_comm z] at he
    exact add_right_cancel he
  · left
    rw [hy,hb] at he
    exact add_right_cancel he
  · exact (avoid hz ha hb hx (by rw [← he,hy];ring)).elim
  · exact (avoid hz hx hy hb (by rw [he,ha];ring)).elim
  · exact (avoid hz hx hy ha (by rw [he,hb];ring)).elim
  · exact h x hx y hy hxy a ha b hb hab he

theorem sidon_exists [Fintype K] {t : ℕ} (h : t^3 < Fintype.card K) :
    ∃ S : Finset K, S.card=t ∧ Sidon S := by
  induction t with
  | zero => exact ⟨∅,card_empty,fun _ hx => (notMem_empty _ hx).elim⟩
  | succ t ih =>
    obtain ⟨T,ht,hs⟩ := ih ((Nat.pow_le_pow_left (Nat.le_succ t) 3).trans_lt h)
    have he : (forbidden T).card < (univ : Finset K).card := by
      refine card_image_le.trans_lt ?_
      rw [card_product,card_product,ht,card_univ]
      rw [← mul_assoc,← sq,← pow_succ]
      exact (Nat.pow_le_pow_left (Nat.le_succ t) 3).trans_lt h
    obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card he
    exact ⟨_,by rw [card_insert_of_notMem (fresh hz),ht],sidon_add hs hz⟩

end Sidon

end
end PlanePack
