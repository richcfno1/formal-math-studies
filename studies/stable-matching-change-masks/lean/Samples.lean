import Changes
import Mathlib.Data.Int.Interval

/-! Finite integration at prescribed breakpoints, with a unit-mass integer version. -/
namespace Marriage

open Finset

variable {V K : Type} [Fintype V] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

def trace (G : Finset K) (w : K → K) (s : K) := ∑ t ∈ G, if t ≤ s then w t else 0

def Samples (S G : Finset K) (w : K → K) : Prop :=
  G ⊆ S ∧ (∀ t ∈ G, 0 < t ∧ 0 < w t) ∧ ∀ s ∈ S, trace G w s = s

theorem sample (S : Finset K) (hn : ∀ s ∈ S, 0 ≤ s) :
    ∃ G w, Samples S G w := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · let b := S.max' h
      have hb : b ∈ S := max'_mem S h
      let U := S.erase b
      obtain ⟨G, w, hg, hp, ht⟩ := ih U (erase_ssubset hb) (fun s hs => hn s (mem_of_mem_erase hs))
      by_cases hu : 0 < b
      · let a := (insert 0 U).max' (insert_nonempty _ _)
        have ha : a ∈ insert 0 U := max'_mem _ _
        have split : ∀ v ∈ U, v < b := fun v hv =>
          lt_of_le_of_ne (le_max' _ _ (mem_of_mem_erase hv)) (mem_erase.mp hv).1
        have ab : a < b := (mem_insert.mp ha).elim (fun e => e ▸ hu) (split a)
        have cap : ∀ v ∈ U, v ≤ a := fun v hv => le_max' _ _ (mem_insert_of_mem hv)
        have tr : trace G w a = a := by
          rcases mem_insert.mp ha with e|e
          · rw [e, trace]
            exact sum_eq_zero fun t ht' => ite_eq_right (hp t ht').1.not_ge
          exact ht a e
        let f := fun t => if t = b then b-a else w t
        refine ⟨insert b G, f, insert_subset hb (hg.trans (erase_subset _ _)), ?_, ?_⟩
        · intro t htg
          rcases mem_insert.mp htg with rfl|htg'
          · exact ⟨hu, by simp [f, ab]⟩
          exact ⟨(hp t htg').1, by simpa [f,(split t (hg htg')).ne] using (hp t htg').2⟩
        intro s hs
        have nb : b ∉ G := fun e => notMem_erase _ _ (hg e)
        have tr' : trace (insert b G) f s = (if b ≤ s then b-a else 0) + trace G w s := by
          rw [trace, trace, sum_insert nb]
          congr 1
          · simp [f]
          exact sum_congr rfl fun t htg => by simp [f,(split t (hg htg)).ne]
        rw [tr']
        by_cases eq : s = b
        · have equal : trace G w b = trace G w a := by
            exact sum_congr rfl fun t htg => by simp [cap t (hg htg), (split t (hg htg)).le]
          simp [eq, equal, tr]
        have e := mem_erase.mpr ⟨eq,hs⟩
        simp [ht s e,(split s e).not_ge]
      refine ⟨∅, fun _ => 0, empty_subset _, by simp, ?_⟩
      intro s hs
      have e := le_antisymm ((show s ≤ b from le_max' _ _ hs).trans (le_of_not_gt hu)) (hn s hs)
      simp [trace, e]
    exact ⟨∅, fun _ => 0, empty_subset _, by simp, fun s hs => (h ⟨s,hs⟩).elim⟩

theorem unit_sample {u s : ℤ} (hs : 0 ≤ s) (hu : s ≤ u) :
    trace (Ioc 0 u) (fun _ => 1) s = s := by
  have e : (Ioc 0 u).filter (fun t => t ≤ s) = Ioc 0 s := by
    ext t
    simp only [mem_filter, mem_Ioc]
    omega
  simp [trace, e, Int.card_Ioc, hs]

end Marriage
