import Lift
import Solver

/-! Compile marginal data into a finite system in the calls at strikes
zero through n+1. The final two values are zero. -/

noncomputable section
namespace Risk
open Finset

variable {A B : Finset ℕ} {P Q : Expect} {p C D : VectorR} {i j n : ℕ}
variable {R S : Finset Line} {r u l : Line} {t x : ℝ}

def basis (i j : ℕ) : ℝ := if j = i then 1 else 0
def cap (i : ℕ) (b : ℝ) : Line := ⟨basis i,b,0⟩
def floorRow (i : ℕ) (b : ℝ) : Line := ⟨fun j => -basis i j,-b,0⟩
def spread (i j : ℕ) (b : ℝ) : Line := ⟨fun k => basis i k - basis j k,b,0⟩
def curvature (j : ℕ) : Line :=
  ⟨fun k => 2*basis (j+1) k - basis j k - basis (j+2) k,0,0⟩

def truncate (n : ℕ) (C : VectorR) (j : ℕ) := if j < n then C j else 0
def constraints (A : Finset ℕ) (p : VectorR) :=
  let n := A.card
  let m := ∑ i ∈ A, p i
  {floorRow 0 m,cap n 0,floorRow n 0, cap (n+1) 0,floorRow (n+1) 0} ∪
  (range (n+2)).image (fun j => cap j m) ∪
  (range n).image (fun j => spread (j+1) j 0) ∪
  (range n).image (fun j => spread j (j+1) 1) ∪
  (range n).image curvature ∪
  A.powerset.image (fun B => cap B.card (m - ∑ i ∈ B, p i))

def book (A : Finset ℕ) (p : VectorR) (R : Finset Line) := constraints A p ∪ R

theorem value_basis (hi : i < n) : value n (basis i) C = C i := by
  simp [value,basis,ite_mul,hi]

theorem value_add (a b : VectorR) :
    value n (fun i => a i + b i) C = value n a C + value n b C := by
  simp [value,add_mul,sum_add_distrib]

theorem value_sub (a b : VectorR) :
    value n (fun i => a i - b i) C = value n a C - value n b C := by
  simp [value,sub_mul,sum_sub_distrib]

theorem value_mul (x : ℝ) (a : VectorR) : value n (fun i => x*a i) C = x*value n a C := by
  simp [value,mul_assoc,mul_sum]

theorem cap_iff (hi : i < n) : 0 ≤ slack n (cap i x) t C ↔ C i ≤ x := by
  simp [cap,slack,value_basis hi]

theorem floor_iff (hi : i < n) : 0 ≤ slack n (floorRow i x) t C ↔ x ≤ C i := by
  simp only [floorRow,slack,zero_mul,add_zero,sub_nonneg]
  have h : value n (fun j => -basis i j) C = - C i := by
    rw [← value_basis hi (C := C)]
    simp [value,neg_mul,sum_neg_distrib]
  rw [h,neg_le_neg_iff]

theorem spread_iff (hi : i < n) (hj : j < n) :
    0 ≤ slack n (spread i j x) t C ↔ C i - C j ≤ x := by
  simp only [slack,spread,value_sub,value_basis hi,value_basis hj,zero_mul,add_zero,sub_nonneg]

theorem curvature_iff (hi : i+2 < n) :
    0 ≤ slack n (curvature i) t C ↔ tail C (i+1) ≤ tail C i := by
  have h₀ : i < n := by omega
  have h₁ : i+1 < n := by omega
  simp only [slack,curvature,value_sub,value_mul,value_basis hi,value_basis h₀,value_basis h₁,
    zero_mul,zero_add,sub_nonneg,tail]
  constructor <;> intro h <;> linarith

theorem Fits.union : Fits n (R ∪ S) t C ↔ Fits n R t C ∧ Fits n S t C := by
  simp only [Fits,forall_mem_union]

theorem Fits.truncate (h : Fits n R t C) : Fits n R t (Risk.truncate n C) := by
  intro r hr
  rw [slack,value_eq (C := Risk.truncate n C) (D := C) (n := n) (fun j hj => ite_eq_left hj)]
  exact h r hr

theorem boxed_book (A : Finset ℕ) (p : VectorR) (R : Finset Line) :
    Boxed (A.card+2) (book A p R) := by
  intro j hj
  refine ⟨cap j (∑ i ∈ A, p i),mem_union_left _ ?_,fun _ _ => rfl⟩
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hj))))))

theorem Valid.fits (h : Valid A p C) (t : ℝ) :
    Fits (A.card+2) (constraints A p) t C := by
  have h₀ : 0 < A.card+2 := by omega
  have h₁ : A.card < A.card+2 := by omega
  have h₂ : A.card+1 < A.card+2 := by omega
  simp only [Fits,constraints,forall_mem_union,forall_mem_insert,mem_singleton,forall_eq,
    forall_mem_image,mem_range,mem_powerset,cap_iff h₁,cap_iff h₂,floor_iff h₀,
    floor_iff h₁,floor_iff h₂]
  refine ⟨⟨⟨⟨⟨⟨h.mean.ge,?_,?_,?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · exact (h.ends _ le_rfl).le
  · exact (h.ends _ le_rfl).ge
  · exact (h.ends _ (by omega)).le
  · exact (h.ends _ (by omega)).ge
  · intro j hj
    exact (cap_iff hj).mpr ((h.bound j).trans h.mean.le)
  · intro j hj
    rw [spread_iff (by omega) (by omega),sub_nonpos]
    exact sub_nonneg.mp (h.nn j)
  · intro j hj
    exact (spread_iff (by omega) (by omega)).mpr (h.one j)
  · intro j hj
    exact (curvature_iff (by omega)).mpr (h.convex j)
  · intro B hB
    rw [cap_iff ((card_le_card hB).trans_lt h₁),le_sub_iff_add_le,← h.mean]
    exact h.cuts B hB

theorem valid_of_fits (h : Fits (A.card+2) (constraints A p) t C)
    (hs : ∀ j, A.card+2 ≤ j → C j = 0) : Valid A p C := by
  have h₀ : 0 < A.card+2 := by omega
  have h₁ : A.card < A.card+2 := by omega
  have h₂ : A.card+1 < A.card+2 := by omega
  simp only [Fits,constraints,forall_mem_union,forall_mem_insert,mem_singleton,forall_eq,
    forall_mem_image,mem_range,mem_powerset,cap_iff h₁,cap_iff h₂,floor_iff h₀,
    floor_iff h₁,floor_iff h₂] at h
  obtain ⟨⟨⟨⟨⟨⟨hl,hu,hv,hw,hx⟩,hb⟩,hd⟩,hm⟩,hc⟩,hq⟩ := h
  have hmean := le_antisymm ((cap_iff h₀).mp (hb h₀)) hl
  have he (j : ℕ) (hj : A.card ≤ j) : C j = 0 := by
    rcases hj.eq_or_lt with hz | hz
    · rw [← hz]; exact le_antisymm hu hv
    rcases (show A.card+1 ≤ j by omega).eq_or_lt with hz' | hz'
    · rw [← hz']; exact le_antisymm hw hx
    exact hs j hz'
  have ht (j : ℕ) (hj : A.card ≤ j) : tail C j = 0 := by
    rw [tail,he j hj,he (j+1) (by omega),sub_self]
  refine ⟨hmean,he,?_,?_,?_,?_⟩
  · intro j
    rcases lt_or_ge j A.card with hj|hj
    · rw [tail,sub_nonneg,← sub_nonpos]
      exact (spread_iff (by omega) (by omega)).mp (hd hj)
    exact (ht _ hj).ge
  · intro j
    rcases lt_or_ge j A.card with hj|hj
    · exact (spread_iff (by omega) (by omega)).mp (hm hj)
    rw [ht _ hj]; exact zero_le_one
  · intro j
    rcases lt_or_ge j A.card with hj|hj
    · exact (curvature_iff (by omega)).mp (hc hj)
    rw [ht _ hj,ht _ (by omega)]
  · intro B hB
    rw [hmean,← le_sub_iff_add_le]
    exact (cap_iff ((card_le_card hB).trans_lt h₁)).mp (hq hB)

theorem truncated_valid (h : Fits (A.card+2) (constraints A p) t C) :
    Valid A p (truncate (A.card+2) C) :=
  valid_of_fits h.truncate (fun _ hj => ite_eq_right (not_lt.mpr hj))

theorem cap_single (i n : ℕ) (x : ℝ) : Single n (cap i x).a := by
  intro j _ k _ hj hk
  simp only [cap,basis] at hj hk
  split_ifs at hj hk <;> first | exact False.elim (lt_irrefl _ (by assumption)) | omega

theorem floor_single (i n : ℕ) (x : ℝ) : Single n (floorRow i x).a := by
  intro j _ k _ hj _
  simp only [floorRow,basis] at hj
  split_ifs at hj <;> norm_num at hj

theorem spread_single (i j n : ℕ) (x : ℝ) : Single n (spread i j x).a := by
  have h (k : ℕ) (hk : 0 < (spread i j x).a k) : k = i := by
    simp only [spread,basis] at hk
    split_ifs at hk <;> first | assumption | norm_num at hk
  exact fun a _ b _ ha hb => (h a ha).trans (h b hb).symm

theorem curvature_single (j n : ℕ) : Single n (curvature j).a := by
  have h (k : ℕ) (hk : 0 < (curvature j).a k) : k = j+1 := by
    simp only [curvature,basis] at hk
    split_ifs at hk <;> first | assumption | norm_num at hk
  exact fun a _ b _ ha hb => (h a ha).trans (h b hb).symm

theorem directed_book (A : Finset ℕ) (p : VectorR) (h : Directed (A.card+2) R) :
    Directed (A.card+2) (book A p R) := by
  unfold Directed book
  rw [forall_mem_union]
  refine ⟨?_,h⟩
  simp only [constraints,forall_mem_union,forall_mem_insert,mem_singleton,forall_eq,
    forall_mem_image,cap_single,floor_single,spread_single,curvature_single,
    implies_true,and_self]

end Risk
