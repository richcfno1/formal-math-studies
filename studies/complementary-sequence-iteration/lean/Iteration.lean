import Complement

noncomputable section
namespace Wu
open Finset
open scoped Classical

variable {B : ℕ → ℕ} {x y n t i j : ℕ}

/-- Exactly the assignments in Algorithm 1, starting at n. -/
def step (B : ℕ → ℕ) (n x : ℕ) := n + countB B x
def walk (B : ℕ → ℕ) (n j : ℕ) := (step B n)^[j] n
def done (B : ℕ → ℕ) (n j : ℕ) := Target B n (walk B n j)
def first (B : ℕ → ℕ) (n j : ℕ) := done B n j ∧ ∀ i < j, ¬ done B n i

theorem walk_next (B : ℕ → ℕ) (n j : ℕ) :
    walk B n (j+1) = n + countB B (walk B n j) :=
  Function.iterate_succ_apply' _ _ _

theorem walks_mono (B : ℕ → ℕ) (n : ℕ) : Monotone (walk B n) := by
  have hm : Monotone (step B n) := by
    intro a b hab
    exact Nat.add_le_add_left (card_le_card (filter_subset_filter _ (Icc_subset_Icc_right hab))) n
  apply monotone_nat_of_le_succ
  intro j
  induction j with
  | zero => rw [walk_next]; exact Nat.le_add_right _ _
  | succ j ih =>
    rw [walk_next B n (j+1),walk_next B n j]
    rw [walk_next] at ih
    exact hm ih

theorem walk_le (h : Target B n y) (j : ℕ) : walk B n j ≤ y := by
  induction j with
  | zero => change n ≤ y; have := h.balance; omega
  | succ j ih =>
    rw [walk_next]
    have hc : countB B (walk B n j) ≤ countB B y :=
      card_le_card (filter_subset_filter _ (Icc_subset_Icc_right ih))
    have := h.balance
    omega

theorem done_iff (h : Target B n y) (j : ℕ) : done B n j ↔ walk B n j = y :=
  ⟨fun hj => h.unique hj,fun hj => by rwa [done,hj]⟩

theorem done_mono (h : done B n i) (hij : i ≤ j) : done B n j := by
  apply (done_iff (show Target B n (walk B n i) from h) j).mpr
  exact le_antisymm (walk_le h j) (walks_mono B n hij)

theorem first_succ (h : done B n (i+1)) (h' : ¬done B n i) :
    first B n (i+1) :=
  ⟨h,fun _ hj hj' => h' (done_mono hj' (by omega))⟩

theorem running (h : Target B n y) (hj : ¬ done B n j) :
    walk B n j < walk B n (j+1) := by
  rw [done_iff h] at hj
  have hb := h.before (lt_of_le_of_ne (walk_le h j) hj)
  have := count_sum B (walk B n j)
  rw [walk_next]
  omega

theorem converges (h : Target B n y) : done B n (countB B y) := by
  have grow (j : ℕ) (hj : ¬ done B n j) : n+j < walk B n (j+1) := by
    induction j with
    | zero =>
      have hh := running h hj
      rw [add_zero]; exact hh
    | succ j ih =>
      have := ih fun hc => hj (done_mono hc (by omega))
      have := running h hj
      omega
  by_contra hn
  have := grow _ hn
  have := walk_le h (countB B y+1)
  have := h.balance
  omega

/-- Right adjoint on errors. The index below uses truncated subtraction. -/
def gate (B : ℕ → ℕ) (t y r : ℕ) := y - B (t-r)
def radius (B : ℕ → ℕ) (t y j : ℕ) := (gate B t y)^[j] 0

theorem radius_next (B : ℕ → ℕ) (t y j : ℕ) :
    radius B t y (j+1) = y - B (t-radius B t y j) :=
  Function.iterate_succ_apply' _ _ _

theorem error_iff (v : Valid B) (h : Target B n y) (ht : countB B y = t) (j r : ℕ) :
    y - walk B n j ≤ r ↔ t ≤ (gate B t y)^[j] r := by
  have he := h.balance
  induction j generalizing r with
  | zero => change y - n ≤ r ↔ t ≤ r; omega
  | succ j ih =>
    rw [walk_next, Function.iterate_succ_apply]
    refine Iff.trans ?_ (ih (gate B t y r))
    have hh := index_le (x := walk B n j) (t := t-r) v
    have hg := (@index_le B y (t-r) v).mp (by omega)
    rw [gate]
    omega

theorem stopping (v : Valid B) (h : Target B n y) (ht : countB B y = t) (j : ℕ) :
    done B n j ↔ t ≤ radius B t y j := by
  rw [done_iff h, radius, ← error_iff v h ht]
  have := walk_le h j
  omega

end Wu
