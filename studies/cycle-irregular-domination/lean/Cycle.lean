import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Cycles

def Vertex (N x : ℤ) : Prop := 0 ≤ x ∧ x < N

def arc (N x y : ℤ) : ℤ := min (x-y).natAbs (N - (x-y).natAbs)

def Adj (N x y : ℤ) : Prop :=
  x+1 = y ∨ x = y+1 ∨ x+1 = y+N ∨ x+N = y+1

inductive Walk (N x : ℤ) : ℤ → ℤ → Prop
  | stay (h : Vertex N x) : Walk N x x 0
  | step {y z k} (w : Walk N x y k) (h : Adj N y z) (hz : Vertex N z) :
      Walk N x z (k+1)

theorem shortest_le {N x y k : ℤ} (w : Walk N x y k) :
    Vertex N x ∧ Vertex N y ∧ arc N x y ≤ k := by
  induction w with
  | stay h =>
    exact ⟨h,h,by unfold arc; omega⟩
  | @step y z k _ h hz ih =>
    refine ⟨ih.1,hz,?_⟩
    obtain ⟨hx,hy,hd⟩ := ih
    unfold Adj at h
    unfold Vertex at hx hy hz
    unfold arc at hd ⊢
    rcases h with h|h|h|h <;> omega

theorem shortest {N x y : ℤ} (hx : Vertex N x) (hy : Vertex N y) :
    Walk N x y (arc N x y) := by
  unfold Vertex at hx hy
  suffices ∀ k : ℕ, arc N x y ≤ k → Walk N x y (arc N x y) by
    exact this (arc N x y).toNat (by omega)
  intro k
  induction k generalizing y with
  | zero =>
    intro h
    unfold arc at h
    have : x = y := by omega
    subst y
    rw [show arc N x x = 0 by unfold arc; omega]
    exact .stay hx
  | succ k ih =>
    intro h
    by_cases eq : x = y
    · subst y
      rw [show arc N x x = 0 by unfold arc; omega]
      exact .stay hx
    have pred : ∃ z, Vertex N z ∧ Adj N z y ∧ arc N x y = arc N x z + 1 := by
      by_cases b : arc N x y = (x-y).natAbs
      · refine ⟨if x < y then y-1 else y+1, ?_⟩
        unfold Vertex Adj arc at *
        split <;> exact ⟨by omega, by omega, by omega⟩
      · refine ⟨if x < y then (if y+1=N then 0 else y+1)
                  else (if y=0 then N-1 else y-1), ?_⟩
        unfold Vertex Adj arc at *
        split_ifs <;> exact ⟨by omega, by omega, by omega⟩
    obtain ⟨z,hz,ha,he⟩ := pred
    rw [he]
    exact .step (ih hz (by omega)) ha hy

/-- A mark is a center followed by its nonnegative label. -/
abbrev Mark := ℤ × ℤ

def Extended (N : ℤ) (L : List Mark) : Prop :=
  (L.map Prod.fst).Nodup ∧ (L.map Prod.snd).Nodup ∧
  (∀ p ∈ L, Vertex N p.1 ∧ 0 ≤ p.2) ∧ 0 ∈ L.map Prod.snd ∧
  ∀ x, Vertex N x → ∃ p ∈ L, arc N p.1 x = p.2

def Optimal (N : ℤ) (L : List Mark) : Prop :=
  Extended N L ∧ ∀ T, Extended N T → L.length ≤ T.length

def conjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ L, Optimal (4*n) L

def vertices (N : ℤ) : List ℤ := List.map Int.ofNat (List.range N.toNat)

theorem vertices_iff {N x : ℤ} : x ∈ vertices N ↔ Vertex N x := by
  simp only [vertices,List.mem_map,List.mem_range,Vertex]
  constructor
  · rintro ⟨j,hj,rfl⟩
    change 0 ≤ (j : ℤ) ∧ (j : ℤ) < N
    omega
  · intro h
    exact ⟨x.toNat,by omega,by change (x.toNat : ℤ) = x; omega⟩

theorem permutes {N : ℤ} {A : List ℤ} (nd : A.Nodup)
    (len : (A.length : ℤ) = N) (bd : ∀ x ∈ A, Vertex N x) :
    ∀ x, Vertex N x → x ∈ A := by
  intro x hx
  by_contra no
  have h := (List.nodup_cons.mpr ⟨no, nd⟩).length_le_of_subset
    (l₂ := vertices N) (by
      rw [List.cons_subset]
      exact ⟨vertices_iff.mpr hx, fun _ ha => vertices_iff.mpr (bd _ ha)⟩)
  simp only [List.length_cons,vertices,List.length_map,List.length_range] at h
  omega

def candidates (N : ℤ) (p : Mark) : List ℤ :=
  if p.2 = 0 then [p.1]
  else [if p.1+p.2 < N then p.1+p.2 else p.1+p.2-N,
        if p.1 < p.2 then p.1-p.2+N else p.1-p.2]

theorem hits {x N : ℤ} {p : Mark} (hx : Vertex N x) (hp : Vertex N p.1)
    (h : arc N p.1 x = p.2) : x ∈ candidates N p := by
  unfold Vertex at hx hp
  unfold arc at h
  unfold candidates
  split_ifs <;> simp only [List.mem_cons,List.not_mem_nil,or_false] <;> omega

theorem count (N : ℤ) (L : List Mark) :
    (L.flatMap (candidates N)).length + (if 0 ∈ L.map Prod.snd then 1 else 0) ≤ 2*L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,List.map_cons]
    by_cases h : p.2 = 0
    · rw [show (candidates N p).length = 1 by simp [candidates,h]]
      simp only [List.mem_cons,h,true_or,↓reduceIte]
      omega
    · rw [show (candidates N p).length = 2 by simp [candidates,h]]
      simp only [List.mem_cons,Ne.symm h,false_or]
      split_ifs at * <;> omega

theorem lower {n : ℕ} {L : List Mark} (hl : Extended (4*n) L) :
    2*n+1 ≤ L.length := by
  obtain ⟨_,_,good,zero,cover⟩ := hl
  have nd : (vertices (4*n)).Nodup :=
    List.nodup_range.map Int.ofNat_injective
  have h := nd.length_le_of_subset (l₂ := L.flatMap (candidates (4*n))) (by
    intro x hx
    have xv := vertices_iff.mp hx
    obtain ⟨p,hp,he⟩ := cover x xv
    exact List.mem_flatMap.mpr ⟨p,hp,hits xv (good _ hp).1 he⟩)
  have q := count (4*n) L
  simp only [zero,↓reduceIte] at q
  simp only [vertices,List.length_map,List.length_range] at h
  omega

end Cycles
