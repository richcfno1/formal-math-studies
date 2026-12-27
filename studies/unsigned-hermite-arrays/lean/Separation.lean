import Taylor

open Polynomial
noncomputable section
namespace Herald
open scoped Classical
variable {ι : Type*}
variable (J : ι → Station) (d : ℕ) (S : Finset ι)

def cover := S.sup J
def reach := (cover J S).card

def separates := ∀ p q : Signal, p.natDegree < d → q.natDegree < d →
  (∀ i ∈ S, reads (J i) p q) → orbit p q

def spans := ∀ A ⊆ S, reach J A < d → d ≤ reach J (S \ A)

theorem cover_mono {A B : Finset ι} (h : A ⊆ B) : cover J A ≤ cover J B :=
  Finset.sup_le_iff.mpr fun _ ha => Finset.le_sup (f := J) (h ha)

theorem reach_mono {A B : Finset ι} (h : A ⊆ B) : reach J A ≤ reach J B :=
  Multiset.card_le_card (cover_mono J h)

theorem all_muted (i : ι) (hi : i ∈ S) : muted (J i) (kernel (cover J S)) := by
  rw [vanish _ _ (live _),full_roots]
  exact Finset.le_sup (f := J) hi

theorem rank_bound (p : Signal) (h : p ≠ 0) (hs : ∀ i ∈ S, muted (J i) p) :
    reach J S ≤ p.natDegree :=
  (Multiset.card_le_card (show cover J S ≤ p.roots from
    Finset.sup_le_iff.mpr fun i hi => (vanish _ _ h).mp (hs i hi))).trans (card_roots' p)

theorem defeat {A B : Finset ι} (hu : S ⊆ A ∪ B)
    (ha : reach J A < d) (hb : reach J B < d) : ¬separates J d S := by
  let u := kernel (cover J A)
  let v := kernel (cover J B)
  have hu' : u.natDegree < d := by unfold u; rw [exact_degree]; exact ha
  have hv' : v.natDegree < d := by unfold v; rw [exact_degree]; exact hb
  intro h
  apply different (live (cover J A)) (live (cover J B))
  apply h (u+v) (v-u) ((natDegree_add_le ..).trans_lt (max_lt hu' hv'))
    ((natDegree_sub_le ..).trans_lt (max_lt hv' hu'))
  intro i hi
  rcases Finset.mem_union.mp (hu hi) with a|b
  · left
    rw [show u+v-(v-u) = u+u by abel]
    exact two_copies _ _ (all_muted J A i a)
  right
  rw [show u+v+(v-u) = v+v by abel]
  exact two_copies _ _ (all_muted J B i b)

theorem complement : separates J d S ↔ spans J d S := by
  constructor
  · intro h A _ ha
    by_contra! hb
    exact defeat J d S (by intro i hi; simp; tauto) ha hb h
  intro h p q hp hq he
  by_contra hn
  have hm : p-q ≠ 0 := fun e => hn (.inl (sub_eq_zero.mp e))
  have ht : p+q ≠ 0 := fun e => hn (.inr (add_eq_zero_iff_eq_neg.mp e))
  let A := S.filter fun i => muted (J i) (p-q)
  have ha := rank_bound J A _ hm fun i hi => (Finset.mem_filter.mp hi).2
  have hb := rank_bound J (S \ A) _ ht fun i hi => (he i (Finset.mem_sdiff.mp hi).1).resolve_left
    fun e => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,e⟩)
  have hl := ha.trans_lt ((natDegree_sub_le ..).trans_lt (max_lt hp hq))
  exact (not_lt.mpr (h A (Finset.filter_subset ..) hl))
    (hb.trans_lt ((natDegree_add_le ..).trans_lt (max_lt hp hq)))

end Herald
