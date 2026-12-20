import Play

namespace ThirdTurn
open Finset
noncomputable section
open scoped Classical

set_option maxHeartbeats 1000000

abbrev Hue := ZMod 3

structure Belt {V : Type} (E : V → V → Prop) (c : ℕ) (w : Hue)
    (F : ℕ → Hue → V) : Prop where
  inj : ∀ {i j : ℕ} {r t : Hue}, i < c → j < c → F i r = F j t → i = j ∧ r = t
  seam : ∀ r, F c r = F 0 (r+w)
  fwd : ∀ i, i < c → ∀ r, E (F i r) (F (i+1) (r+1))
  back : ∀ i, i < c → ∀ r, E (F (i+1) r) (F i (r+1))
  home : ∀ i, i+1=c → ∀ r, Targets E (F c r) (F i (r+1)) (F 1 (r+w+1))
  mid : ∀ i, i+2 ≤ c → ∀ r,
    Targets E (F (i+1) r) (F i (r+1)) (F (i+2) (r+1))

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {s : Finset V}
variable {c i j : ℕ} {w r t : Hue} {F G : ℕ → Hue → V}

theorem plus_one (r : Hue) : r+1+1 = r+2 := by revert r; decide
theorem plus_two (r : Hue) : r+2+1 = r := by revert r; decide
theorem one_two (r : Hue) : r+1+2=r := by revert r; decide
theorem dist_one (r : Hue) : r+1 ≠ r := by revert r; decide
theorem dist_two (r : Hue) : r+2 ≠ r := by revert r; decide
theorem dist_pair (r : Hue) : r+1 ≠ r+2 := by revert r; decide

omit [DecidableEq V] in
theorem Belt.ne (L : Belt E c w F) (hi : i < c) (hj : j < c)
    (h : i ≠ j ∨ r ≠ t) : F i r ≠ F j t := by
  intro e
  have := L.inj hi hj e
  grind

omit [DecidableEq V] in
theorem Belt.off (L : Belt E c w F) (hl : 0 < i) (hu : i < c)
    (hj : j ≤ c) (hne : i ≠ j) : F i r ≠ F j t := by
  by_cases e : j=c
  · subst j; rw [L.seam]
    exact L.ne hu (by omega) (Or.inl hl.ne')
  · exact L.ne hu (by omega) (Or.inl hne)

def edge (F : ℕ → Hue → V) (i : ℕ) (r : Hue) (right : Bool) :=
  if right then F (i+2) r else F i r

def cross (F : ℕ → Hue → V) (i : ℕ) (r : Hue) (right : Bool) (s : Finset V) :=
  (s.erase (F (i+1) r)).erase (edge F i (r+1) right)

def next (F : ℕ → Hue → V) (i : ℕ) (r : Hue) (a b : Bool) (s : Finset V) :=
  let t := cross F i r b (cross F i (r+1) a s)
  (t.erase (F (i+1) (r+2))).erase (F (i+2) r)

omit [DecidableEq V] in
theorem Belt.fromEdge (L : Belt E c w F) (h : i+2 ≤ c) (b : Bool) :
    E (edge F i r b) (F (i+1) (r+1)) := by
  cases b
  · exact L.fwd _ (by omega) _
  · exact L.back (i+1) (by omega) r

omit [DecidableEq V] in
theorem Belt.away (L : Belt E c w F) (h : i+2 ≤ c) (b : Bool) :
    F (i+1) r ≠ edge F i t b := by
  cases b <;> exact L.off (by omega) (by omega) (by omega) (by omega)

theorem offer (L : Belt E c w F) (hi : i+2 ≤ c)
    (k : ∀ b : Bool, edge F i (r+1) b ∈ s →
      ¬ P E (edge F i (r+1) b) (cross F i r b s)) :
    P E (F (i+1) r) (s.erase (F (i+1) r)) := by
  apply branch (L.mid i hi r)
  · intro h; exact k false (mem_erase.mp h).2
  · intro h; exact k true (mem_erase.mp h).2

theorem cross_sub (F : ℕ → Hue → V) (i : ℕ) (r : Hue) (b : Bool) (s : Finset V) :
    cross F i r b s ⊆ s := by
  exact (erase_subset _ _).trans (erase_subset _ _)

theorem enter (L : Belt E c w F) (hi : i+2 ≤ c) (a : Bool)
    (hu : F (i+1) (r+2) ∈ s)
    (k : P E (F (i+1) (r+2)) ((cross F i r a s).erase (F (i+1) (r+2)))) :
    ¬ P E (edge F i (r+1) a) (cross F i r a s) := by
  have h := L.fromEdge (r:=r+1) hi a
  rw [plus_one] at h
  exact jump h (mem_erase.mpr ⟨L.away hi a,mem_erase.mpr
    ⟨L.ne (by omega) (by omega) (Or.inr (dist_two _)),hu⟩⟩) k

theorem three_finish (L : Belt E c w F) (hi : i+2 ≤ c)
    (a : Bool) (h0 : F i r ∉ s)
    (h1 : F (i+1) r ∈ s) (h2 : F (i+1) (r+2) ∈ s)
    (k : ∀ b : Bool, F (i+2) r ∈ s → ¬ P E (F (i+2) r) (next F i r a b s)) :
    ¬ P E (edge F i (r+1+1) a) (cross F i (r+1) a s) := by
  apply enter L hi a
  · rwa [one_two]
  rw [one_two]
  apply offer L hi
  intro b _
  apply enter L hi b
  · exact mem_erase.mpr ⟨L.away hi a,mem_erase.mpr
      ⟨L.ne (by omega) (by omega) (Or.inr (dist_pair r).symm),h2⟩⟩
  have h := L.mid i hi (r+2)
  rw [plus_two] at h
  apply branch h
  · intro u
    exact (h0 ((cross_sub ..) ((cross_sub ..) (mem_erase.mp u).2))).elim
  · intro u
    exact k b ((cross_sub ..) ((cross_sub ..) (mem_erase.mp u).2))

theorem three (L : Belt E c w F) (hi : i+2 ≤ c)
    (h0 : F i r ∉ s) (h : ∀ t, F (i+1) t ∈ s)
    (k : ∀ a b : Bool, edge F i (r+1+1) a ∈ s →
      F (i+2) r ∈ s → ¬ P E (F (i+2) r) (next F i r a b s)) :
    ¬ P E (F i r) s := by
  apply jump (L.fwd i (by omega) r) (h _)
  apply offer L hi
  intro a ha
  exact three_finish L hi a h0 (h _) (h _) (fun b => k a b ha)

theorem next_taken (F : ℕ → Hue → V) (i : ℕ) (r : Hue) (a b : Bool) (s : Finset V) :
    F (i+2) r ∉ next F i r a b s := notMem_erase _ _

theorem next_sub (F : ℕ → Hue → V) (i : ℕ) (r : Hue) (a b : Bool) (s : Finset V) :
    next F i r a b s ⊆ s :=
  (erase_subset _ _).trans ((erase_subset _ _).trans ((cross_sub ..).trans (cross_sub ..)))

theorem next_far {x : V} {a b : Bool} (h : x ∈ s)
    (hd : ∀ j, i ≤ j → j ≤ i+2 → ∀ t, x ≠ F j t) :
    x ∈ next F i r a b s := by
  cases a <;> cases b <;> simp (disch:=omega) [next,cross,edge,h,hd]

end
end ThirdTurn
