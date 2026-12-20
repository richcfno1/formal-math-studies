import Fan

namespace Scatter
namespace Wheels

open Finset
open scoped Classical

variable {b m : ℕ} {S : Finset (Vertex b m)}

def row (S : Finset (Vertex b m)) (i : Fin m) := S.filter (fun x => slot i x=i)

theorem decompose (hm : 0 < m) (a : ∀ j, hub j ∉ S) :
    S.card = ∑ i : Fin m, (row S i).card := by
  let d : Fin m := ⟨0,hm⟩
  have e : Set.MapsTo (slot d) (↑S : Set (Vertex b m)) ↑(univ : Finset (Fin m)) :=
    fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise e]
  apply sum_congr rfl
  intro i _
  congr 1
  ext x
  rcases x with j|⟨k,v⟩
  · have bad : Sum.inl j ∉ S := a j
    simp [row,bad]
  · simp only [row,mem_filter]
    rfl

theorem member {i : Fin m} {x : Vertex b m} (a : ∀ j, hub j ∉ S)
    (h : x ∈ row S i) : ∃ u, x=site i u := by
  obtain ⟨mx,e⟩ := mem_filter.mp h
  rcases x with j|⟨k,v⟩
  · exact (a j mx).elim
  · change k=i at e
    exact ⟨v,by rw [e]; rfl⟩

theorem two_centers (legal : (fan b m).Admissible ((fan b m).survive S)) (i : Fin m) :
    1 < (row S i).card := by
  by_contra! small
  have empty_hub := no_hub legal.1
  have select : ∃ d, ∀ x ∈ row S i, x=site i d := by
    by_cases non : (row S i).Nonempty
    · obtain ⟨a,t⟩ := non
      obtain ⟨d,e⟩ := member empty_hub t
      exact ⟨d,fun x hx => (card_le_one.mp small _ hx _ t).trans e⟩
    · exact ⟨0,fun x hx => (non ⟨x,hx⟩).elim⟩
  obtain ⟨d,sel⟩ := select
  have safe (x : Pos) (far : ¬close d x) : site i x ∈ (fan b m).survive S := by
    apply ((fan b m).survives S _).mpr
    rintro (j|⟨j,y⟩) t n
    · exact empty_hub j t
    · obtain ⟨rfl,ne⟩ := (same _ _ _ _).mp n
      have e := sel _ (mem_filter.mpr ⟨t,rfl⟩)
      simp [site] at e
      exact far (e ▸ ne)
  obtain ⟨x,y,z,a,b',c,xy,yz,far⟩ := local_path d
  have path : (fan b m).Reach ((fan b m).survive S) (site i x) (site i z) :=
    .step (.edge (safe _ a) (safe _ b') ((same _ _ _ _).mpr ⟨rfl,xy⟩))
      ((same _ _ _ _).mpr ⟨rfl,yz⟩) (safe _ c)
  exact far ((same _ _ _ _).mp (legal.2 path)).2

theorem same_row {x y : Vertex b m} {i : Fin m}
    (legal : (fan b m).Admissible ((fan b m).survive S)) (non : S.Nonempty)
    (hx : x ∈ (fan b m).survive S) (hy : y ∈ (fan b m).survive S)
    (sx : slot i x=i) (sy : slot i y=i) : (fan b m).near x y := by
  obtain ⟨u,rfl⟩ := member (hub_destroyed non) (mem_filter.mpr ⟨hx,sx⟩)
  obtain ⟨v,rfl⟩ := member (hub_destroyed non) (mem_filter.mpr ⟨hy,sy⟩)
  obtain ⟨d,md,e,me,ne⟩ := one_lt_card.mp (two_centers legal i)
  obtain ⟨p,rfl⟩ := member (no_hub legal.1) md
  obtain ⟨q,rfl⟩ := member (no_hub legal.1) me
  have far {z w : Pos} (mz : site i z ∈ row S i) (mw : site i w ∈ (fan b m).survive S) :
      ¬close z w := fun c => ((fan b m).survives S _).mp mw _
        (mem_filter.mp mz).1 ((same _ _ _ _).mpr ⟨rfl,c⟩)
  exact (same _ _ _ _).mpr ⟨rfl,local_clique p q u v (fun e => ne (by rw [e]))
    (far md hx) (far md hy) (far me hx) (far me hy)⟩

theorem score_cap (hm : 0 < m) (legal : (fan b m).Admissible ((fan b m).survive S)) :
    (fan b m).score S ≤ -(m:ℤ) := by
  let G := fan b m
  let R := G.reps (G.survive S)
  have non := Graph.used (connected b m) (incomplete b hm) legal.cut
  have q : G.Pack (G.survive S) R := G.reps_pack _
  have ra : ∀ a, hub a ∉ R := fun a t => hub_destroyed non a (q.sub t)
  have bound : ∀ i, (row R i).card + 1 ≤ (row S i).card := by
    intro i
    have e : (row R i).card ≤ 1 := by
      apply card_le_one.mpr
      intro x mx y my
      obtain ⟨r,sx⟩ := mem_filter.mp mx
      obtain ⟨s,sy⟩ := mem_filter.mp my
      exact q.sep r s (.edge (q.sub r) (q.sub s) (same_row legal non (q.sub r) (q.sub s) sx sy))
    have := two_centers legal i
    omega
  have h := sum_le_sum (s:=univ) (fun i _ => bound i)
  rw [sum_add_distrib,← decompose hm ra,← decompose hm (no_hub legal.1)] at h
  simp at h
  change (R.card : ℤ) - S.card ≤ -(m:ℤ)
  omega

end Wheels
end Scatter
