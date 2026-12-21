import SquareClass
import LowSet

/-! # Incompatible bounds on the column of a common free coordinate -/

namespace Trigger
open Finset
variable {α : Type} [LinearOrder α] {V : Finset α} {B R : Finset (Finset α)}

/-- Every square with free coordinate i lies above a row of B missing i.
There are at most four such sets above each possible core row. -/
theorem square_column_B (hb : B ⊆ V.powerset) (hu : UC B) (i : α) :
    ((squareGroup V B {i}).card:ℝ) ≤ 4 * (B.card - col B i) := by
  let G := squareGroup V B {i}
  have hg : G ⊆ Up V B := (filter_subset _ _).trans (filter_subset _ _)
  have sub : G.image (coreRow B) ⊆ B.filter (fun x => i ∉ x) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,hf⟩ := (mem_filter.mp hy).2
    rw [mem_singleton] at hj
    subst j
    exact mem_filter.mpr ⟨core_mem hu (hg hy),
      disjoint_right.mp (basin_eq hf).2 (mem_singleton_self _)⟩
  have bound : G.card ≤ 4 * (G.image (coreRow B)).card := by
    apply card_le_mul_card_image
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨A,_,hc,he⟩ := (mem_filter.mp (mem_filter.mp hy).1).2
    have eq := basin_sum hb (core_mem hu (hg hy)) (fun _ => 1)
    rw [he] at eq
    simp only [sum_const,nsmul_eq_mul,mul_one,card_powerset,hc] at eq
    refine (card_le_card (filter_subset_filter (fun x => coreRow B x = coreRow B y) hg)).trans ?_
    exact le_of_eq (by exact_mod_cast eq)
  have le : (G.card:ℝ) ≤ 4 * ((B.filter (fun x => i ∉ x)).card:ℝ) :=
    by exact_mod_cast bound.trans (Nat.mul_le_mul_left 4 (card_le_card sub))
  have eq : col B i + ((B.filter (fun x => i ∉ x)).card:ℝ) = B.card := by
    unfold col
    exact_mod_cast card_filter_add_card_filter_not (s := B) (fun x => i ∈ x)
  change (G.card:ℝ) ≤ _
  linarith only [le,eq]

/-- A row of R witnessing i, together with a row of B, forces the core to
contain i. Its intersection with the upper shadow of the group is small. -/
theorem square_column_R (hb : B ⊆ V.powerset) (hu : UC B) (hr : R ⊆ V.powerset)
    (hs : ∀ x ∈ R, ∀ y ∈ B, x ∪ y ∈ B) (i : α) :
    (((squareGroup V B {i}).card:ℝ) + (lowSet V B 2).card) * col R i ≤
      (2:ℝ)^V.card * (lowSet V B 2).card := by
  let G := squareGroup V B {i}
  let E := squareCover V B G
  let J := R.filter (fun x => i ∈ x)
  let T := Up V J
  obtain ⟨he,heu,he'⟩ := square_cover_data hu (show G ⊆ squareSet V B from filter_subset _ _)
  have ht : J ⊆ T := by
    intro x hx
    exact mem_filter.mpr ⟨hr (mem_filter.mp hx).1,x,hx,Subset.rfl⟩
  have sub : E ∩ T ⊆ lowSet V B 2 := by
    intro t h
    obtain ⟨hte,htt⟩ := mem_inter.mp h
    rcases mem_union.mp hte with hg | hl
    · obtain ⟨htV,y,hy,hyt⟩ := mem_filter.mp hg
      obtain ⟨hy',j,hj,hfree⟩ := mem_filter.mp hy
      rw [mem_singleton] at hj
      subst j
      obtain ⟨z,hz,hzy⟩ := (mem_filter.mp (mem_filter.mp hy').1).2
      obtain ⟨x,hx,hxt⟩ := (mem_filter.mp htt).2
      obtain ⟨hxr,hix⟩ := mem_filter.mp hx
      have hic : i ∈ coreRow B t :=
        sub_core (hs x hxr z hz) (union_subset hxt (hzy.trans hyt)) (mem_union_left _ hix)
      exact square_lost hb hu hy' hfree htV hyt
        (fun hf => disjoint_left.mp (basin_eq hf).2 hic (mem_singleton_self _))
    · exact hl
  have hle : col R i ≤ (T.card:ℝ) := by unfold col; exact_mod_cast card_le_card ht
  have hint : ((E ∩ T).card:ℝ) ≤ (lowSet V B 2).card := by exact_mod_cast card_le_card sub
  have hh := harris_cube he (show T ⊆ V.powerset from filter_subset _ _) heu (up_upper V J)
  exact (mul_le_mul he' hle (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
    (hh.trans (mul_le_mul_of_nonneg_left hint (by positivity)))

/-- After substituting the two column estimates, the remaining quadratic
has positive leading coefficient and negative discriminant. -/
theorem square_column_gap {N p a r b x y η : ℝ}
    (hN : 0 < N) (hp : 0 ≤ p) (hn : 0 ≤ η)
    (ha : N/9 + 9*p + 10*η < a) (hle : b ≤ r)
    (hc : r + b - η ≤ 2 * (x+y)) (hb : a ≤ 4 * (b-y)) (hr : (a+p)*x ≤ N*p) :
    False := by
  have hx : (N/9 + 9*p)/4 ≤ x := by linarith only [ha,hle,hc,hb,hn]
  have hu : N/9 + 10*p ≤ a+p := by linarith only [ha,hn]
  have hm := (mul_le_mul hu hx (by positivity) (by linarith only [ha,hN,hp,hn])).trans hr
  linarith only [hm,sq_nonneg (180*p-17*N/9),sq_pos_of_pos hN]

theorem square_contradiction (hb : B ⊆ V.powerset) (hu : UC B) (hr : R ⊆ V.powerset)
    (hs : ∀ x ∈ R, ∀ y ∈ B, x ∪ y ∈ B) (hle : B.card ≤ R.card)
    (η : ℝ) (hn : 0 ≤ η)
    (hc : ∀ i ∈ V, (R.card:ℝ) + B.card - η ≤ 2 * (col R i + col B i))
    (hlarge : (2:ℝ)^V.card / 6 + 9 * ((lowSet V B 2).card:ℝ) + 10 * η ≤
      (squareSet V B).card) : False := by
  obtain ⟨i,hi,ha⟩ := square_common hb hu (by linarith only [hlarge,hn])
  exact square_column_gap (by positivity) (Nat.cast_nonneg _) hn
    (by linarith only [hlarge,ha]) (by exact_mod_cast hle) (hc i hi)
    (square_column_B hb hu i) (square_column_R hb hu hr hs i)

end Trigger
