import Book

/-! Parameter certificates and the largest calibrated call curve. -/

noncomputable section
namespace Risk
open Finset

variable {A B : Finset ℕ} {P Q : Expect} {p C D : VectorR} {i j n : ℕ}
variable {R S : Finset Line} {r u l : Line} {t x : ℝ}

def Feasible (A : Finset ℕ) (p : VectorR) (R : Finset Line) (t : ℝ) (C : VectorR) :=
  Realizes A p C ∧ Fits (A.card+2) R t C

def Top (A : Finset ℕ) (p : VectorR) (R : Finset Line) (t : ℝ) (C : VectorR) :=
  Feasible A p R t C ∧ ∀ D, Feasible A p R t D → D ≤ C

def envelope (A : Finset ℕ) (p : VectorR) (R : Finset Line) (t : ℝ) :=
  truncate (A.card+2) (solve (A.card+2) (book A p R) t)

theorem Feasible.valid (h : Feasible A p R t C) : Valid A p C :=
  realization_iff.mp h.1

theorem Feasible.book_fits (h : Feasible A p R t C) : Fits (A.card+2) (book A p R) t C :=
  Fits.union.mpr ⟨h.valid.fits t,h.2⟩

theorem Feasible.pass (h : Feasible A p R t C) : Pass (A.card+2) (book A p R) t :=
  h.book_fits.pass

theorem attain (h : Pass (A.card+2) (book A p R) t) :
    Feasible A p R t (envelope A p R t) := by
  have h₀ := Fits.union.mp (solve_fits (boxed_book A p R) h)
  exact ⟨realize (truncated_valid h₀.1),h₀.2.truncate⟩

theorem feasible_iff :
    (∃ C, Feasible A p R t C) ↔ Pass (A.card+2) (book A p R) t :=
  ⟨fun ⟨_,h⟩ => h.pass,fun h => ⟨_,attain h⟩⟩

theorem universal (g : Directed (A.card+2) R) (h : Pass (A.card+2) (book A p R) t) :
    Top A p R t (envelope A p R t) := by
  refine ⟨attain h,?_⟩
  intro D hd j
  unfold envelope truncate
  split
  next hj => exact greatest (boxed_book A p R) (directed_book A p g) hd.book_fits j hj
  next hj => exact (hd.valid.ends j (by omega)).le

theorem top_unique (h : Top A p R t C) (g : Top A p R t D) : C = D :=
  le_antisymm (g.2 C h.1) (h.2 D g.1)

def ceilingRows (n : ℕ) (R : Finset Line) := (terminal n R).filter (fun r => r.d < 0)

def ceiling (n : ℕ) (R : Finset Line) :=
  let E := (ceilingRows n R).image (fun r => r.b/(-r.d))
  if h : E.Nonempty then E.min' h else 0

theorem ceiling_exists (h : Pass n R t) (hB : ∃ B, ∀ x, Pass n R x → x ≤ B) :
    (ceilingRows n R).Nonempty := by
  obtain ⟨B,hb⟩ := hB
  by_contra hn
  have ht := hb t h
  have hp : Pass n R (B+1) := by
    intro r hr
    have hd : 0 ≤ r.d := le_of_not_gt (fun h' => hn ⟨r,mem_filter.mpr ⟨hr,h'⟩⟩)
    linarith [h r hr,mul_le_mul_of_nonneg_left ht hd]
  linarith [hb (B+1) hp]

theorem ceiling_spec (h : (ceilingRows n R).Nonempty) :
    (∃ r ∈ ceilingRows n R, ceiling n R = r.b/(-r.d)) ∧
    ∀ r ∈ ceilingRows n R, ceiling n R ≤ r.b/(-r.d) := by
  let E := (ceilingRows n R).image (fun r => r.b/(-r.d))
  have he : E.Nonempty := h.image _
  unfold ceiling
  dsimp only
  rw [dite_eq_left he]
  obtain ⟨r,hr,hr'⟩ := mem_image.mp (min'_mem E he)
  exact ⟨⟨r,hr,hr'.symm⟩,fun u hu => min'_le E _ (mem_image_of_mem _ hu)⟩

theorem Pass.bound (h : Pass n R t) (he : (ceilingRows n R).Nonempty) :
    t ≤ ceiling n R := by
  obtain ⟨r,hr,hr'⟩ := (ceiling_spec he).1
  obtain ⟨hm,hd⟩ := mem_filter.mp hr
  rw [hr',le_div_iff₀ (neg_pos.mpr hd)]
  linarith [h r hm]

theorem Pass.until (h : Pass n R t) (he : (ceilingRows n R).Nonempty)
    (hx : t ≤ x) : Pass n R x ↔ x ≤ ceiling n R := by
  refine ⟨fun h' => h'.bound he,?_⟩
  intro hu r hr
  rcases lt_or_ge r.d 0 with hd|hd
  · have hh := hu.trans ((ceiling_spec he).2 _ (mem_filter.mpr ⟨hr,hd⟩))
    linarith [(le_div_iff₀ (neg_pos.mpr hd)).mp hh]
  · linarith [h r hr,mul_le_mul_of_nonneg_left hx hd]

theorem parametric_top (g : Directed (A.card+2) R) (h : Feasible A p R t C)
    (hB : ∃ B, ∀ x D, Feasible A p R x D → x ≤ B) :
    let U := ceiling (A.card+2) (book A p R)
    Top A p R U (envelope A p R U) ∧ ∀ x D, Feasible A p R x D → x ≤ U := by
  obtain ⟨B,hb⟩ := hB
  have he := ceiling_exists h.pass ⟨B,fun x hx => hb x _ (attain hx)⟩
  exact ⟨universal g ((h.pass.until he (h.pass.bound he)).mpr le_rfl),
    fun _ _ hf => hf.pass.bound he⟩

end Risk
