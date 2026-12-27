import Mathlib.Data.Fintype.Perm
import Stability
import Uniform

/-! Position marginals of arbitrary random orders and an affine minimax certificate. -/
noncomputable section
namespace Priority
open Finset

section Aggregation

variable {I : Type} [Fintype I] (N : ℕ) (Q : I → Lottery)

def Balanced := ∀ i j, i ≤ j → j < N →
  (∑ a, (Q a).ab i j) = 1 ∧ (∑ a, (Q a).ba i j) = 1

theorem tri_sum (f : I → ℕ → ℕ → ℝ) :
    (∑ a, tri N (f a)) = tri N (fun i j => ∑ a, f a i j) := by
  unfold tri
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem test_sum (h : Balanced N Q) (C : ℝ) (k p : ℕ) :
    (∑ a, test (Q a) N C k p) = test flat N C k p := by
  unfold test
  rw [tri_sum N (fun a => row (Q a) C k p)]
  apply tri_congr
  intro i j hi hj
  obtain ⟨ha,hb⟩ := h i j hi hj
  simp only [row,flat,sum_add_distrib,← sum_mul,ha,hb]

theorem size_sum (h : Balanced N Q) :
    (∑ a, size (Q a) N) = (N : ℝ)*(N+1) := by
  rw [← mass_flat]
  unfold size
  rw [tri_sum N (fun a i j => (Q a).ab i j + (Q a).ba i j)]
  apply tri_congr
  intro i j hi hj
  obtain ⟨ha,hb⟩ := h i j hi hj
  simp only [flat,sum_add_distrib,ha,hb]

/-- The particular scripts below have identical outsider rankings throughout the horizon. -/
def Anonymous (C z : ℝ) := ∀ a k, k ≤ N →
  envy (Q a) N C (script k (N+1)) (value k) ≤ z * size (Q a) N

theorem anonymous_script (k t : ℕ) (ht : t < N) :
    (script k (N+1)).other t = first k := by
  simp [script,ht.ne]

theorem anonymous_sum (h : Balanced N Q) (C : ℝ) {k : ℕ} (hk : k ≤ N) :
    (∑ a, envy (Q a) N C (script k (N+1)) (value k)) = frontier N C k := by
  simp_rw [scripted_envy _ _ _ _ _ (by omega : k < N+1)]
  rw [test_sum _ _ h,last_test _ _ _ hk]

theorem minimax (h : Balanced N Q) {C z : ℝ} (hc : 1 ≤ C) (hz : 0 ≤ z)
    (hs : Anonymous N Q C z) : Fair flat N C (z * size flat N) := by
  rw [uniform_iff _ _ hc (mul_nonneg hz (size_nn _ _))]
  intro k hk
  rw [← anonymous_sum N Q h C hk,mass_flat,← size_sum N Q h,mul_sum]
  exact sum_le_sum fun a _ => hs a k hk

theorem equalizers (h : Balanced N Q) {C z : ℝ} (hs : Anonymous N Q C z)
    {k : ℕ} (hk : k ≤ N) (he : frontier N C k = z * size flat N) (a : I) :
    envy (Q a) N C (script k (N+1)) (value k) = z * size (Q a) N := by
  rw [← anonymous_sum N Q h C hk,mass_flat,← size_sum N Q h,mul_sum] at he
  exact (hs a k hk).eq_of_not_lt fun ha => he.not_lt
    (sum_lt_sum (fun b _ => hs b k hk) ⟨a,mem_univ _,ha⟩)

end Aggregation

abbrev Pair (N : ℕ) := Fin (N+1) × Fin (N+1)

structure Orders (N : ℕ) (T : Type) [Fintype T] where
  rank : T → Equiv.Perm (Fin (N+1))
  w : T → ℝ
  nn : ∀ t, 0 ≤ w t
  mass : (∑ t, w t) = 1

variable {N : ℕ} {T : Type} [Fintype T] (R : Orders N T)

def spot (t : T) (i j : ℕ) : Pair N :=
  if h : i ≤ j ∧ j < N then
    (R.rank t ⟨i,by omega⟩, R.rank t ⟨j+1,by omega⟩)
  else (0,0)

def cell (a : Pair N) (i j : ℕ) : ℝ := ∑ t, if a = spot R t i j then R.w t else 0

theorem cell_nn (a : Pair N) (i j : ℕ) : 0 ≤ cell R a i j := by
  apply sum_nonneg
  intro t _
  split
  · exact R.nn t
  · exact le_rfl

def marginal (a : Pair N) : Lottery := ⟨cell R a,cell R a.swap,cell_nn _ _,cell_nn _ _⟩

theorem orders_balanced : Balanced N (marginal R) := by
  intro i j _ _
  constructor
  · simp only [marginal,cell]
    rw [sum_comm]
    simp [R.mass]
  · simp only [marginal,cell]
    rw [sum_comm]
    simp [show ∀ a b : Pair N, a.swap = b ↔ a = b.swap by simp [Prod.swap_eq_iff_eq_swap],
      R.mass]

theorem order_minimax {C z : ℝ} (hc : 1 ≤ C) (hz : 0 ≤ z)
    (hs : Anonymous N (marginal R) C z) :
    Fair flat N C (z * ((N : ℝ)*(N+1))) := by
  rw [← mass_flat]
  exact minimax _ _ (orders_balanced R) hc hz hs

theorem atom_mass (a : Pair N) (t : T) :
    tri N (fun i j => if a = spot R t i j then R.w t else 0) =
      if (R.rank t).symm a.1 < (R.rank t).symm a.2 then R.w t else 0 := by
  let x := (R.rank t).symm a.1
  let y := (R.rank t).symm a.2
  have he (i j : ℕ) (hi : i ≤ j) (hj : j < N) :
      a = spot R t i j ↔ x.val = i ∧ y.val = j+1 := by
    simp only [spot,hi,hj,and_self,dite_true,Prod.ext_iff,← Equiv.symm_apply_eq,Fin.ext_iff]
    rfl
  change _ = if x < y then R.w t else 0
  split
  · rename_i h
    rw [tri,sum_eq_single_of_mem (y.val-1) (mem_range.mpr (by omega))]
    · rw [sum_eq_single_of_mem x.val (mem_range.mpr (by omega)),
        ite_eq_left ((he _ _ (by omega) (by omega)).mpr ⟨rfl,by omega⟩)]
      intro i hi hne
      have := mem_range.mp hi
      rw [ite_eq_right (by rw [he _ _ (by omega) (by omega)]; omega)]
    · intro j hj hne
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      have := mem_range.mp hj
      rw [ite_eq_right (by rw [he _ _ (by omega) (by omega)]; omega)]
  · unfold tri
    apply sum_eq_zero
    intro j hj
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    have := mem_range.mp hj
    dsimp only
    rw [ite_eq_right (by rw [he _ _ (by omega) (by omega)]; omega)]

theorem marginal_size (a : Pair N) :
    size (marginal R a) N = if a.1 = a.2 then 0 else 1 := by
  rw [size,tri_add]
  simp only [marginal]
  unfold cell
  rw [← tri_sum N (fun t i j => if a = spot R t i j then R.w t else 0),
    ← tri_sum N (fun t i j => if a.swap = spot R t i j then R.w t else 0)]
  simp_rw [atom_mass]
  rw [← sum_add_distrib]
  split
  · rename_i h
    simp [h]
  · rename_i h
    rw [← R.mass]
    apply sum_congr rfl
    intro t _
    have he := (R.rank t).symm.injective.ne h
    rcases lt_or_gt_of_ne he with h|h
    · simp [h,not_lt.mpr h.le]
    · simp [h,not_lt.mpr h.le]

theorem bad_ordered_pair {C z : ℝ} (hc : 1 ≤ C) (hz : 0 ≤ z)
    (hn : ¬ Fair flat N C (z * ((N : ℝ)*(N+1)))) :
    ∃ a : Pair N, a.1 ≠ a.2 ∧ ∃ k ≤ N, z <
      envy (marginal R a) N C (script k (N+1)) (value k) := by
  by_contra! hh
  apply hn
  apply order_minimax R hc hz
  intro a k hk
  by_cases ha : a.1 = a.2
  · have hs : envy (marginal R a) N C (script k (N+1)) (value k) = 0 := by
      rw [scripted_envy _ _ _ _ _ (by omega)]
      have h0 : size (marginal R a) N = 0 := by simp [marginal_size,ha]
      have hzero (i j : ℕ) (hi : i ≤ j) (hj : j < N) :
          (marginal R a).ab i j = 0 ∧ (marginal R a).ba i j = 0 := by
        let f := fun s t => (marginal R a).ab s t + (marginal R a).ba s t
        have h1 (s t) : 0 ≤ f s t := add_nonneg (cell_nn _ _ _ _) (cell_nn _ _ _ _)
        have h2 : f i j ≤ size (marginal R a) N :=
          (single_le_sum (f := fun s => f s j) (fun s _ => h1 s j)
            (mem_range.mpr (by omega : i < j+1))).trans
          (single_le_sum (f := fun t => ∑ s ∈ range (t+1), f s t)
            (fun t _ => sum_nonneg fun s _ => h1 s t) (mem_range.mpr hj))
        rw [h0] at h2
        unfold f at h2
        constructor <;> linarith [(marginal R a).hab i j,(marginal R a).hba i j]
      apply Eq.trans _ (show tri N (fun _ _ => 0) = 0 by simp [tri])
      apply tri_congr
      intro i j hi hj
      obtain ⟨h1,h2⟩ := hzero i j hi hj
      simp [row,h1,h2]
    simp [hs,marginal_size,ha]
  · simpa [marginal_size,ha] using hh a ha k hk

end Priority

/-! Conditioning a uniform full permutation by moving two named agents
to the front, preserving the order of everyone else. -/
noncomputable section
namespace Priority
open Finset

abbrev Order (N : ℕ) := Equiv.Perm (Fin (N+1))

variable {N : ℕ} {T : Type} [Fintype T] {G : Type} [DecidableEq G]

def slot (i j x : ℕ) : ℕ :=
  if x = 0 then i else if x = 1 then j+1 else
    if x-2 < i then x-2 else if x-2 < j then x-1 else x

def pack (i j : ℕ) (hi : i ≤ j) (hj : j < N) : Order N :=
  Equiv.ofBijective
    (fun x => ⟨slot i j x.val, by unfold slot;split_ifs <;> omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro x y he
      rw [Fin.ext_iff] at he ⊢
      dsimp only [slot] at he
      split_ifs at he <;> omega,rfl⟩)

def layout (N i j : ℕ) (rev : Bool) : Order N :=
  if h : i ≤ j ∧ j < N then
    if rev then (pack i j h.1 h.2) * Equiv.swap 0 ⟨1,by omega⟩
    else pack i j h.1 h.2
  else 1

def uniformOrder (N : ℕ) : Orders N (Order N) where
  rank t := t
  w _ := 1 / (Fintype.card (Order N) : ℝ)
  nn _ := by positivity
  mass := by
    have h := Fintype.card_pos_iff.mpr (show Nonempty (Order N) from ⟨1⟩)
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast h.ne')]

def front (π : Order N) : Pair N := (π 0,π ⟨min 1 N,by omega⟩)

theorem fronts (t : Order N) {i j : ℕ} (hi : i ≤ j) (hj : j < N) :
    front (t * layout N i j false) = spot (uniformOrder N) t i j ∧
    front (t * layout N i j true) = (spot (uniformOrder N) t i j).swap := by
  simp only [layout,hi,hj,and_self,dite_true,front,Equiv.Perm.mul_apply,spot,uniformOrder]
  rw [show (⟨min 1 N,by omega⟩ : Fin (N+1)) = ⟨1,by omega⟩ by ext;dsimp;omega]
  simp only [Bool.false_eq_true,ite_false,ite_true,Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
  exact ⟨rfl,rfl⟩


theorem outsider_slot {i j x : ℕ} (hi : i ≤ j) (hj : j < N) (hx : x+2 < N+1)
    (rev : Bool) :
    (layout N i j rev ⟨x+2,hx⟩).val = if x < i then x else if x < j then x+1 else x+2 := by
  have ha : (⟨x+2,hx⟩ : Fin (N+1)) ≠ 0 := by intro h;rw [Fin.ext_iff] at h;dsimp at h;omega
  have hb : (⟨x+2,hx⟩ : Fin (N+1)) ≠ ⟨1,by omega⟩ := by
    intro h;rw [Fin.ext_iff] at h;dsimp at h;omega
  simp only [layout,hi,hj,and_self,dite_true]
  cases rev <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne ha hb] <;>
    change slot i j (x+2) = _ <;> simp [slot]

/-- Orientation-specific responses. The normalized permutation labels the
two agents first, followed by the outsiders in their actual order. -/
def total (R : Orders N T) (a : Pair N) (f g : Order N → ℕ → ℕ → ℝ) :=
  tri N fun i j => ∑ t,
    ((if a = spot R t i j then R.w t else 0) * f (R.rank t * layout N i j false) i j +
     (if a.swap = spot R t i j then R.w t else 0) * g (R.rank t * layout N i j true) i j)

theorem total_fixed (R : Orders N T) (a : Pair N) (f g : ℕ → ℕ → ℝ) :
    total R a (fun _ => f) (fun _ => g) =
      tri N (fun i j => (marginal R a).ab i j*f i j + (marginal R a).ba i j*g i j) := by
  simp only [total,marginal,cell,sum_add_distrib,sum_mul]

theorem total_one (R : Orders N T) (a : Pair N) (ha : a.1 ≠ a.2) :
    total R a (fun _ _ _ => 1) (fun _ _ _ => 1) = 1 := by
  rw [total_fixed R a (fun _ _ => 1) (fun _ _ => 1)]
  simp only [mul_one]
  exact (marginal_size R a).trans (ite_eq_right ha)

def weight (a : Pair N) (t : Order N) :=
  if a = front t then (uniformOrder N).w t else 0

theorem condition (a : Pair N) (f g : Order N → ℕ → ℕ → ℝ) :
    total (uniformOrder N) a f g =
    ∑ t, weight a t * tri N (fun i j => f t i j + g t i j) := by
  simp_rw [← tri_scale]
  rw [tri_sum N (fun t i j => weight a t * (f t i j + g t i j))]
  apply tri_congr
  intro i j hi hj
  simp only [mul_add,sum_add_distrib]
  congr 1
  · apply Fintype.sum_equiv (Equiv.mulRight (layout N i j false))
    intro t
    change _ = weight a (t * layout N i j false) * f (t * layout N i j false) i j
    rw [weight,(fronts t hi hj).1]
    rfl
  apply Fintype.sum_equiv (Equiv.mulRight (layout N i j true))
  intro t
  change _ = weight a (t * layout N i j true) * g (t * layout N i j true) i j
  simp only [weight,(fronts t hi hj).2,Prod.swap_eq_iff_eq_swap]
  rfl


theorem uniform_average (a : Pair N) (ha : a.1 ≠ a.2) (f g : Order N → ℕ → ℕ → ℝ)
    {z : ℝ} (h : ∀ t, tri N (fun i j => f t i j + g t i j) ≤ z * size flat N) :
    total (uniformOrder N) a f g ≤ z := by
  have hc := total_one (uniformOrder N) a ha
  rw [condition] at hc ⊢
  calc
    _ ≤ ∑ t, weight a t * (z * size flat N) := by
      apply sum_le_sum
      intro t _
      apply mul_le_mul_of_nonneg_left (h t)
      unfold weight
      split
      · exact (uniformOrder N).nn _
      · exact le_rfl
    _ = z * ∑ t, weight a t * size flat N := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = z := by
      change (∑ t, weight a t * size flat N) = 1 at hc
      rw [hc,mul_one]

def fullEnvy (R : Orders N T) (a : Pair N) (C : ℝ) (D : Order N → Scene G) (u : G → ℝ) :=
  total R a
    (fun t i j => pay u (D t).B (later (D t) (D t).A i j) - C * pay u (D t).A (stock (D t) i))
    (fun t i j => pay u (D t).B (stock (D t) i) - C * pay u (D t).A (later (D t) (D t).B i j))

theorem anonymous_full (R : Orders N T) (a : Pair N) (C : ℝ) (D : Scene G) (u : G → ℝ) :
    fullEnvy R a C (fun _ => D) u = envy (marginal R a) N C D u :=
  total_fixed R a _ _

theorem fair_full (a : Pair N) (ha : a.1 ≠ a.2) {C z : ℝ}
    (h : Fair flat N C (z * size flat N)) (D : Order N → Scene G)
    (u : G → ℝ) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hd : ∀ t, Honest (D t).A u) :
    fullEnvy (uniformOrder N) a C D u ≤ z := by
  apply uniform_average a ha
  intro t
  have hx := h (D t) u hu (hd t)
  unfold envy entry at hx
  simpa only [flat,one_mul] using hx


/-- Fix rankings by name. Only outsiders that can actually act are constrained. -/
def ByName (D : Order N → Scene G) :=
  ∃ (S : Finset G) (A B : Ranking G) (r : Fin (N+1) → Ranking G), ∀ t,
    (D t).initial = S ∧ (D t).A = A ∧ (D t).B = B ∧
      ∀ i, ∀ hi : i+2 < N+1, (D t).other i = r (t ⟨i+2,hi⟩)

def FullFair (R : Orders N T) (C z : ℝ) := ∀ a : Pair N, a.1 ≠ a.2 →
  ∀ {X : Type} [DecidableEq X] (D : Order N → Scene X), ByName D →
    ∀ u : X → ℝ, (∀ x, 0 ≤ u x ∧ u x ≤ 1) → (∀ t, Honest (D t).A u) →
      fullEnvy R a C D u ≤ z

theorem full_lower (R : Orders N T) {C z : ℝ} (hc : 1 ≤ C) (hz : 0 ≤ z)
    (h : FullFair R C z) : Fair flat N C (z * size flat N) := by
  rw [mass_flat]
  by_contra hn
  obtain ⟨a,ha,k,_,he⟩ := bad_ordered_pair R hc hz hn
  have hd : ByName (N := N) (fun _ => script k (N+1)) := by
    refine ⟨_,_,_,fun _ => first k,fun _ => ⟨rfl,rfl,rfl,?_⟩⟩
    intro i hi
    exact anonymous_script N k i (by omega)
  rw [← anonymous_full] at he
  exact he.not_ge (h a ha _ hd _ (fun x => by unfold value flag;split <;> norm_num)
    (fun _ => script_honest _ _))

theorem full_minimax (R : Orders N T) {C z : ℝ} (hc : 1 ≤ C) (hz : 0 ≤ z)
    (h : FullFair R C z) : FullFair (uniformOrder N) C z := by
  intro a ha X _ D _ u hu hd
  exact fair_full a ha (full_lower R hc hz h) D u hu hd

theorem full_iff (N : ℕ) {C z : ℝ} (hc : 1 ≤ C) (hz : 0 ≤ z) :
    FullFair (uniformOrder N) C z ↔ ∀ k ≤ N, frontier N C k ≤ z * size flat N := by
  rw [← uniform_iff _ _ hc (mul_nonneg hz (size_nn _ _))]
  refine ⟨full_lower _ hc hz,?_⟩
  intro h a ha X _ D _ u hu hd
  exact fair_full a ha h D u hu hd

end Priority
