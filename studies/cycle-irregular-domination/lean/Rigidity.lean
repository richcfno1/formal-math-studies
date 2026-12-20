import Cycle
import Mathlib.Data.List.Dedup

namespace Cycles

def trim (n : ℕ) (L : List Mark) := L.filter (fun p => decide (p.2 ≤ (2*n : ℤ)))

theorem trim_iff (n : ℕ) (L : List Mark) (p : Mark) :
    p ∈ trim n L ↔ p ∈ L ∧ p.2 ≤ (2*n : ℤ) := by simp [trim]

theorem useful {n : ℕ} {L : List Mark} (h : Extended (4*n) L) :
    Extended (4*n) (trim n L) := by
  have sub : (trim n L).Sublist L := List.filter_sublist
  obtain ⟨hc,hj,hb,h0,hx⟩ := h
  refine ⟨hc.sublist (sub.map _),hj.sublist (sub.map _),fun p hp => hb p (sub.subset hp),?_,?_⟩
  · obtain ⟨p,hp,ep⟩ := List.mem_map.mp h0
    exact List.mem_map.mpr ⟨p,(trim_iff _ _ _).mpr ⟨hp,by omega⟩,ep⟩
  · intro x hv
    obtain ⟨p,hp,ep⟩ := hx x hv
    refine ⟨p,(trim_iff _ _ _).mpr ⟨hp,?_⟩,ep⟩
    unfold arc at ep
    omega

theorem all_radii {n : ℕ} {L : List Mark} (h : Extended (4*n) L) :
    (trim n L).length = 2*n+1 ∧ ∀ j : ℤ, 0 ≤ j → j ≤ 2*n → j ∈ L.map Prod.snd := by
  have ht := useful h
  have nd := ht.2.1
  have hb : ∀ j ∈ (trim n L).map Prod.snd, Vertex (2*n+1) j := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    exact ⟨(ht.2.2.1 _ hp).2, by have := ((trim_iff _ _ _).mp hp).2; omega⟩
  have le := nd.length_le_of_subset (l₂ := vertices (2*n+1))
    (fun j hj => vertices_iff.mpr (hb _ hj))
  simp only [vertices,List.length_map,List.length_range] at le
  have lo := lower ht
  refine ⟨by omega,?_⟩
  intro j h0 hj
  have sub : (trim n L).Sublist L := List.filter_sublist
  exact (sub.map _).subset (permutes nd (by rw [List.length_map]; omega) hb j ⟨h0,by omega⟩)

def contacts (n : ℕ) (p : Mark) :=
  if p.2 = 2*n then [if p.1+p.2 < 4*n then p.1+p.2 else p.1+p.2-4*n]
  else candidates (4*n) p

theorem contact {n : ℕ} {x : ℤ} {p : Mark} (hx : Vertex (4*n) x) (hp : Vertex (4*n) p.1)
    (h : arc (4*n) p.1 x = p.2) : x ∈ contacts n p := by
  unfold contacts
  split
  · unfold Vertex at hx hp
    unfold arc at h
    split <;> simp only [List.mem_singleton] <;> omega
  · exact hits hx hp h

theorem capacity (n : ℕ) (hn : 0 < n) (L : List Mark) :
    (L.flatMap (contacts n)).length + (if 0 ∈ L.map Prod.snd then 1 else 0) +
      (if (2*n : ℤ) ∈ L.map Prod.snd then 1 else 0) ≤ 2*L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,List.map_cons]
    have len : (contacts n p).length =
        if p.2 = 2*n then 1 else if p.2 = 0 then 1 else 2 := by
      unfold contacts candidates
      split_ifs <;> rfl
    rw [len]
    simp only [List.mem_cons]
    by_cases e : p.2 = 0
    · simp only [e, show (0:ℤ) ≠ 2*n by omega,show (2*n:ℤ) ≠ 0 by omega,true_or,false_or,↓reduceIte]
      omega
    by_cases f : p.2 = 2*n
    · simp only [f, show (0:ℤ) ≠ 2*n by omega,true_or,false_or,↓reduceIte]
      omega
    simp only [e,f,Ne.symm e,Ne.symm f,false_or,↓reduceIte]
    omega

theorem exact_hits {n : ℕ} {L : List Mark} (hn : 0 < n) (h : Extended (4*n) L) :
    ((trim n L).flatMap (contacts n)).Nodup := by
  have ht := useful h
  have le := capacity n hn (trim n L)
  have z := ht.2.2.2.1
  have m := (all_radii ht).2 (2*n) (by omega) le_rfl
  simp only [z,m,↓reduceIte,(all_radii h).1] at le
  let T := (trim n L).flatMap (contacts n)
  have nd : (vertices (4*n)).Nodup := List.nodup_range.map Int.ofNat_injective
  have lo := nd.length_le_of_subset (l₂ := T.dedup) (by
    intro x hx
    have xv := vertices_iff.mp hx
    obtain ⟨p,hp,he⟩ := ht.2.2.2.2 x xv
    exact List.mem_dedup.mpr (List.mem_flatMap.mpr
      ⟨p,hp,contact xv (ht.2.2.1 p hp).1 he⟩))
  simp only [vertices,List.length_map,List.length_range] at lo
  have eq := (List.dedup_sublist T).eq_of_length_le (by
    change T.length + 1 + 1 ≤ 2*(2*n+1) at le
    omega)
  have ht1 := List.nodup_dedup T
  rw [eq] at ht1
  exact ht1

theorem unique_cover {n : ℕ} {L : List Mark} (hn : 0 < n) (h : Extended (4*n) L)
    (x : ℤ) (hx : Vertex (4*n) x) :
    ∃! p, p ∈ L ∧ arc (4*n) p.1 x = p.2 := by
  obtain ⟨p,hp,ep⟩ := h.2.2.2.2 x hx
  refine ⟨p,⟨hp,ep⟩,?_⟩
  intro q hq
  have a : p ∈ trim n L := (trim_iff _ _ _).mpr ⟨hp,by unfold arc at ep; omega⟩
  have b : q ∈ trim n L := (trim_iff _ _ _).mpr ⟨hq.1,by
    have he := hq.2; unfold arc at he; omega⟩
  have pa := contact hx (h.2.2.1 _ hp).1 ep
  have pb := contact hx (h.2.2.1 _ hq.1).1 hq.2
  have dis := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp (exact_hits hn h)).2
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp a
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp b
  subst p q
  rcases lt_trichotomy i j with lt|eq|gt
  · exact False.elim (List.disjoint_left.mp (dis i j hi hj lt) pa pb)
  · subst j; rfl
  · exact False.elim (List.disjoint_left.mp (dis j i hj hi gt) pb pa)

end Cycles
