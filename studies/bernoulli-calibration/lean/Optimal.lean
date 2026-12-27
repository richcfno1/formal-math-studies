import Calibration

/-! Every linear objective has an attained maximum. An objective with
at most one negative call coefficient preserves a greatest maximizer. -/

noncomputable section
namespace Risk
open Finset

variable {A B : Finset ℕ} {P Q : Expect} {p C D : VectorR} {i j n : ℕ}
variable {R S : Finset Line} {r u l : Line} {t x : ℝ}
variable {a : VectorR}

def query (a : VectorR) : Line := ⟨fun i => -a i,0,-1⟩

def priceBook (A : Finset ℕ) (p : VectorR) (R : Finset Line) (a : VectorR) :=
  book A p (insert (query a) R)

def Static (R : Finset Line) := ∀ r ∈ R, r.d = 0

def ask (A : Finset ℕ) (p : VectorR) (R : Finset Line) (a : VectorR) :=
  ceiling (A.card+2) (priceBook A p R a)

def quote (A : Finset ℕ) (p : VectorR) (R : Finset Line) (a : VectorR) :=
  envelope A p (insert (query a) R) (ask A p R a)

theorem ask_iff (hs : Static R) :
    Feasible A p (insert (query a) R) t C ↔
    Feasible A p R 0 C ∧ t ≤ value (A.card+2) a C := by
  have hx : Fits (A.card+2) R t C ↔ Fits (A.card+2) R 0 C := by
    unfold Fits
    constructor <;> intro h r hr <;> simpa [slack,hs r hr] using h r hr
  have hq : 0 ≤ slack (A.card+2) (query a) t C ↔ t ≤ value (A.card+2) a C := by
    simp [slack,query,value,neg_mul,sum_neg_distrib]
  unfold Feasible
  rw [← hx]
  unfold Fits
  rw [forall_mem_insert,hq]
  exact and_left_comm.trans (and_comm.trans (by simp only [and_assoc]))

theorem price_iff (hs : Static R) :
    Pass (A.card+2) (priceBook A p R a) t ↔
    ∃ C, Feasible A p R 0 C ∧ t ≤ value (A.card+2) a C := by
  simp only [priceBook,← feasible_iff,ask_iff hs]

theorem Valid.valueBound (h : Valid A p C) (a : VectorR) :
    value (A.card+2) a C ≤ ∑ i ∈ range (A.card+2), |a i| * ∑ j ∈ A, p j := by
  apply sum_le_sum
  intro i _
  exact mul_le_mul (le_abs_self _) ((h.bound i).trans h.mean.le)
    (h.nonneg i) (abs_nonneg _)

theorem ask_rows (hs : Static R) (h : Feasible A p R 0 C) (a : VectorR) :
    (ceilingRows (A.card+2) (priceBook A p R a)).Nonempty := by
  have hp := (price_iff (A := A) (p := p) (a := a) hs).mpr ⟨_,h,le_rfl⟩
  apply ceiling_exists hp
  refine ⟨∑ i ∈ range (A.card+2), |a i| * ∑ j ∈ A, p j,?_⟩
  intro x hx
  obtain ⟨D,hd,hu⟩ := (price_iff hs).mp hx
  exact hu.trans (hd.valid.valueBound a)

theorem price_upper (hs : Static R) (h : Feasible A p R 0 C) (a : VectorR) :
    value (A.card+2) a C ≤ ask A p R a :=
  ((price_iff (A := A) (p := p) (a := a) hs).mpr ⟨_,h,le_rfl⟩).bound (ask_rows hs h a)

theorem price_pass (hs : Static R) (h : Feasible A p R 0 C) (a : VectorR) :
    Pass (A.card+2) (priceBook A p R a) (ask A p R a) := by
  have hp := (price_iff (A := A) (p := p) (a := a) hs).mpr ⟨_,h,le_rfl⟩
  exact (hp.until (ask_rows hs h a) (price_upper hs h a)).mpr le_rfl

theorem exact_price (hs : Static R) (h : Feasible A p R 0 C) (a : VectorR) :
    Feasible A p R 0 (quote A p R a) ∧
    value (A.card+2) a (quote A p R a) = ask A p R a := by
  obtain ⟨hf,hu⟩ := (ask_iff hs).mp (attain (price_pass hs h a))
  exact ⟨hf,le_antisymm (price_upper hs hf a) hu⟩

theorem query_top (hs : Static R) (h : Feasible A p R 0 C) (hg : Directed (A.card+2) R)
    (ha : Single (A.card+2) (query a).a)
    (hd : Feasible A p R 0 D) (he : value (A.card+2) a D = ask A p R a) :
    D ≤ quote A p R a := by
  have hh : Directed (A.card+2) (insert (query a) R) := by
    unfold Directed
    rw [forall_mem_insert]
    exact ⟨ha,hg⟩
  exact (universal hh (price_pass hs h a)).2 D ((ask_iff hs).mpr ⟨hd,he.ge⟩)

def digital (j : ℕ) := fun i => basis j i - basis (j+1) i
def mass (j : ℕ) := fun i => basis j i - 2*basis (j+1) i + basis (j+2) i

theorem digital_tail (hj : j ≤ A.card) :
    value (A.card+2) (digital j) C = tail C j := by
  unfold digital
  rw [value_sub,value_basis (by omega),value_basis (by omega),tail]

theorem mass_atom (hj : j < A.card) :
    value (A.card+2) (mass j) C = atom C (j+1) := by
  unfold mass
  rw [value_add,value_sub,value_mul,value_basis (by omega),value_basis (by omega),
    value_basis (by omega),atom,tail,tail]
  ring

theorem digital_single (n j : ℕ) : Single n (query (digital j)).a := by
  have he : (query (digital j)).a = (spread (j+1) j 0).a := by
    funext i
    simp [query,digital,spread]
  rw [he]; exact spread_single _ _ _ _

theorem mass_single (n j : ℕ) : Single n (query (mass j)).a := by
  have he : (query (mass j)).a = (curvature j).a := by
    funext i
    simp only [query,mass,curvature]; ring
  rw [he]; exact curvature_single _ _

end Risk
