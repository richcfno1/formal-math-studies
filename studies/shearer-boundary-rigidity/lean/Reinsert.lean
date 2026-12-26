import Boundary
import Distance
import Layers

/-!
# A test using only single and double deletions

An omitted set with at least two vertices admits one insertion at controlled
cost. The same control holds for *every* insertion if we always keep out
a vertex whose deletion has maximum value.
-/

open Finset
open scoped Classical
noncomputable section
namespace Shearer
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {p : V → ℝ} {S T : Finset V}

variable [Fintype V] {c m : ℝ} {D : ℕ} {u v : V}

def PairTest (G : SimpleGraph V) (p : V → ℝ) (c : ℝ) : Prop :=
  ∀ u v : V, u ≠ v → c * Z G p ((univ.erase u).erase v) ≤
    max (Z G p (univ.erase u)) (Z G p (univ.erase v))

def CanReturn (G : SimpleGraph V) (p : V → ℝ) (c : ℝ) : Prop :=
  ∀ K : Finset V, 1 < K.card → ∃ i ∈ K, c * Z G p (univ \ K) ≤ Z G p (univ \ K.erase i)

omit [DecidableEq V] in
theorem boundary_closed (hb : Boundary G p) (A : Finset V) : Closed G p A := by
  intro B _
  by_cases he : B = univ
  · rw [he,hb.2.1]
  exact (hb.2.2 _ he).le

theorem pair_sdiff (u v : V) : (univ : Finset V) \ {u,v} = (univ.erase u).erase v := by
  ext i
  simp [and_comm]

theorem return_pair (h : CanReturn G p c) : PairTest G p c := by
  intro u v huv
  obtain ⟨i, hi, he⟩ := h {u,v} (by simp [huv])
  rw [pair_sdiff] at he
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl
  · apply le_max_of_le_right
    rw [erase_insert (by simp [huv] : i ∉ ({v} : Finset V)),sdiff_singleton_eq_erase] at he
    exact he
  · apply le_max_of_le_left
    rw [show ({u,i} : Finset V) = {i,u} by ext; simp [or_comm],erase_insert (by simp [huv.symm] : i ∉ ({u} : Finset V)),sdiff_singleton_eq_erase] at he
    exact he

theorem return_vertex (hb : Boundary G p) (hne : u ≠ v) (hu : u ∉ S) (hv : v ∉ S)
    (h : c * Z G p ((univ.erase u).erase v) ≤ Z G p (univ.erase u)) :
    c * Z G p S ≤ Z G p (insert v S) := by
  have ha := boundary_interior hb u
  have hs : S ⊆ (univ.erase u).erase v :=
    subset_erase.mpr ⟨subset_erase.mpr ⟨subset_univ _, hu⟩, hv⟩
  have hpos := ha S (hs.trans (erase_subset _ _))
  have he := extend_anti (fun i => (hb.1 i).le)
    (fun T hT => ha T (hT.trans (erase_subset v (univ.erase u)))) (notMem_erase _ _) hs
  unfold extendQuot at he
  rw [insert_erase (mem_erase.mpr ⟨hne.symm,mem_univ _⟩)] at he
  exact (le_div_iff₀ hpos).mp (((le_div_iff₀ (ha _ (erase_subset _ _))).mpr h).trans he)

theorem pair_return (hb : Boundary G p) (h : PairTest G p c) : CanReturn G p c := by
  intro K hk
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp hk
  have huo : u ∉ univ \ K := by simp [hu]
  have hvo : v ∉ univ \ K := by simp [hv]
  rcases le_max_iff.mp (h u v hne) with he | he
  · refine ⟨v,hv,?_⟩
    rw [sdiff_erase (mem_univ v)]
    exact return_vertex hb hne huo hvo he
  · refine ⟨u,hu,?_⟩
    rw [sdiff_erase (mem_univ u)]
    rw [erase_right_comm] at he
    exact return_vertex hb hne.symm hvo huo he

theorem diameter_returns (hc : G.Connected) (hd : ∀ i j, G.dist i j ≤ D)
    (hb : Boundary G p) (hm : 0 < m) (hp : ∀ i, m ≤ p i) :
    CanReturn G p (Real.sqrt (m^(D+1))) := by
  intro K hk
  obtain ⟨u,hu,v,hv,hne,hr⟩ := nearest_route hc hk
  have hs : univ \ K ⊆ univ.erase u := subset_erase.mpr ⟨subset_univ _, by simp [hu]⟩
  have hi : Interior G p (univ \ K) := fun _ ht => boundary_interior hb u _ (ht.trans hs)
  have hm1 := (hp u).trans (boundary_unit hb u)
  have hpair := pair_bound hm hm1 hp hi (by simp [hu]) (by simp [hv]) hne
    (boundary_closed hb _ _ Subset.rfl) hr
  have hpow := pow_le_pow_of_le_one hm.le hm1 (Nat.add_le_add_right (hd u v) 1)
  let a := Z G p (insert u (univ \ K))
  let b := Z G p (insert v (univ \ K))
  have ha : 0 ≤ a := boundary_closed hb _ _ Subset.rfl
  have hsq : (Real.sqrt (m^(D+1)) * Z G p (univ \ K)) ^ 2 ≤ (max a b) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sq (max a b)]
    refine (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)).trans (hpair.trans ?_)
    exact mul_le_mul (le_max_left a b) (le_max_right a b)
      (boundary_closed hb _ _ Subset.rfl) (ha.trans (le_max_left _ _))
  rcases le_max_iff.mp (le_of_sq_le_sq hsq (ha.trans (le_max_left a b))) with h | h
  · exact ⟨u, hu, by rwa [sdiff_erase (mem_univ u)]⟩
  · exact ⟨v, hv, by rwa [sdiff_erase (mem_univ v)]⟩

theorem full_tail (hb : Boundary G p) (h : PairTest G p c) : Tail G p univ c 1 := by
  intro k hk
  refine mass_step (boundary_closed hb _) fun K hK => ?_
  exact pair_return hb h K ((mem_powersetCard.mp hK).2.symm ▸ Nat.lt_succ_of_le hk)

def Peak (G : SimpleGraph V) (p : V → ℝ) (u : V) : Prop :=
  ∀ i, Z G p (univ.erase i) ≤ Z G p (univ.erase u)

theorem peak_tail (hb : Boundary G p) (h : PairTest G p c) (hu : Peak G p u)
    (hs : S ⊆ univ.erase u) : Tail G p S c 0 := by
  intro k _
  refine mass_step (boundary_closed hb _) fun K hK => ?_
  obtain ⟨hks,he⟩ := mem_powersetCard.mp hK
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < K.card by omega)
  have hvu := (mem_erase.mp (hs (hks hv))).1
  refine ⟨v,hv,?_⟩
  rw [sdiff_erase (hks hv)]
  refine return_vertex hb hvu.symm (fun h' => (mem_erase.mp (hs (mem_sdiff.mp h').1)).1 rfl)
    (by simp [hv]) ?_
  have ht := h u v hvu.symm
  rwa [max_eq_left (hu v)] at ht

theorem peak_mass (hu : Peak G p u) :
    mass (Z G p) univ 1 ≤ (univ : Finset V).card * Z G p (univ.erase u) := by
  rw [mass_one, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i _ => hu i

theorem peak_positive (hb : Boundary G p) (h : PairTest G p c) (hc : 0 < c)
    (hu : Peak G p u) {r : ℝ} (hr : 1 ≤ r) (hs : 4 * ((univ : Finset V).card : ℝ) * (r-1) ≤ c)
    (ht : T ⊆ univ.erase u) :
    r ^ T.card * Z G p T / 2 ≤ Z G (fun i => r * p i) T := by
  refine radial_sub (boundary_closed hb _) hc (peak_tail hb h hu ht) hr (le_trans ?_ hs)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (subset_univ T))) (by norm_num)) (sub_nonneg.mpr hr)

end Shearer
