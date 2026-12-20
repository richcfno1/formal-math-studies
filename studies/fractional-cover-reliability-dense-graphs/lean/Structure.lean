import Binary
import Degree

namespace FRel

open SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V}

def Center (G : SimpleGraph V) (x : V) := ∀ u v, Gᶜ.Adj u v → x=u ∨ x=v

theorem clash (h : Triple G) (x : V) : ¬ Center G x := by
  obtain ⟨a,b,c,u,v,w⟩ := h
  intro l
  have p := l a b u
  have q := l a c v
  have r := l b c w
  have := u.ne
  have := v.ne
  have := w.ne
  grind

variable [Fintype V]

theorem centerIff (x : V) :
    Center G x ↔ Gᶜ.degree x = Gᶜ.edgeFinset.card := by
  rw [← Gᶜ.card_incidenceFinset_eq_degree]
  constructor
  · intro p
    apply congrArg Finset.card
    refine Finset.Subset.antisymm (Gᶜ.incidenceFinset_subset x) ?_
    rintro ⟨⟨u,v⟩⟩ h
    rw [incidenceFinset_eq_filter]
    exact Finset.mem_filter.mpr ⟨h,by simpa using p u v (by simpa using h)⟩
  intro d a b e
  have eq := Finset.eq_of_subset_of_card_le (Gᶜ.incidenceFinset_subset x) d.ge
  have z : s(a,b) ∈ Gᶜ.incidenceFinset x := by rw [eq]; simpa using e
  rw [incidenceFinset_eq_filter] at z
  simpa using (Finset.mem_filter.mp z).2

theorem below {H : SimpleGraph V} (z : G.edgeFinset.card = H.edgeFinset.card)
    {x : V} (p : Center H x) (a : ∀ v, ¬ Center G v) :
    ∀ v, H.degree x < G.degree v := by
  intro v
  have u := Gᶜ.degree_le_card_edgeFinset v
  have b := mt (centerIff v).mpr (a v)
  have c := (centerIff x).mp p
  rw [degree_compl] at b c u
  have q := complement G
  have r := complement H
  have := G.degree_lt_card_verts v
  have := H.degree_lt_card_verts x
  omega

theorem winsAtFirst {H : SimpleGraph V} (z : G.edgeFinset.card = H.edgeFinset.card)
    {x : V} (p : Center H x) (a : ∀ v, ¬ Center G v)
    {e : ℝ} (b : Small (Fintype.card V) e) :
    prob G e (1/2) < prob H e (1/2) := loses x (below z p a) b

theorem winsAtSecond {H : SimpleGraph V} (z : G.edgeFinset.card = H.edgeFinset.card)
    (a : ¬ Triple G) (u : Triple H) {e : ℝ} (b : Small (Fintype.card V) e) :
    prob G ((1-e)/2) e < prob H ((1-e)/2) e := by
  apply fewer b
  rw [countNoTriple a,show Gᶜ.edgeFinset.card = Hᶜ.edgeFinset.card by
    have := complement G
    have := complement H
    omega]
  exact countTriple u

def Test (G : SimpleGraph V) (m : ℕ) (p q : ℝ) :=
  ∀ H : SimpleGraph V, Class H m → prob H p q ≤ prob G p q

theorem disjointTests {m : ℕ} {A B : SimpleGraph V} (a : Class A m) (b : Class B m)
    {x : V} (u : Center A x) (v : Triple B) (g : Class G m)
    {e : ℝ} (p : Small (Fintype.card V) e) :
    ¬ (Test G m e (1/2) ∧ Test G m ((1-e)/2) e) := by
  rintro ⟨h,k⟩
  by_cases t : Triple G
  · exact (winsAtFirst (g.2.trans a.2.symm) u (clash t) p).not_ge (h A a)
  exact (winsAtSecond (g.2.trans b.2.symm) t v p).not_ge (k B b)

end
end FRel
