import Atoms

/-! The exact obstruction at one point is an inversion on positive support. -/
namespace Marriage

open Finset

variable {V K : Type} [Fintype V] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

variable {Ω : Type} {L R : Ω → V → V → ℕ} {o : Ω}
variable {X : V → V → K} {u : K}

def Coherent (L : Ω → V → V → ℕ) (X : V → V → K) : Prop :=
  ∀ a b i j k, 0 < X i j → 0 < X i k → (L a i j < L a i k ↔ L b i j < L b i k)

def Aligned (L : Ω → V → V → ℕ) (X : V → V → K) (u : K) : Prop :=
  ∀ t, 0 < t → t ≤ u → ∃ p, ∀ a, Slice (L a) X t p

theorem slice_at (hs : Reports L R) (h : Feasible L R X u) (he : Aligned L X u)
    (a : Ω) (i j : V) (hp : 0 < X i j) :
    ∃ t p, p i = j ∧ ∀ b, Slice (L b) X t p := by
  obtain ⟨hl,hr⟩ := endpoints ((hs a).1 i) ((h a).1 i) ((h a).2.1 i) j
  obtain ⟨p,hp'⟩ := he _ (add_pos_of_nonneg_of_pos hl hp) hr
  exact ⟨_, p, hit_unique ((hs a).1 i) ((h a).1 i) (hp' a i) ⟨by linarith,le_rfl⟩, hp'⟩

theorem infer_order (hs : Reports L R) (h : Feasible L R X u) (he : Aligned L X u) :
    Coherent L X := by
  intro a b i j k hj hk
  obtain ⟨t,p,ep,hp⟩ := slice_at hs h he a i j hj
  obtain ⟨s,q,eq,hq⟩ := slice_at hs h he a i k hk
  have direct : ∀ c, L c i j < L c i k → t < s := by
    intro c e
    have u₁ := hp c i
    have u₂ := hq c i
    rw [ep] at u₁
    rw [eq] at u₂
    exact (u₁.2.trans (earlier ((hs c).1 i) ((h c).1 i) e)).trans_lt u₂.1
  have reverse : ∀ c, t < s → j ≠ k → L c i j < L c i k := by
    intro c e ne
    rcases lt_trichotomy (L c i j) (L c i k) with v|v|v
    · exact v
    · exact (ne ((hs c).1 i v)).elim
    have u₁ := hp c i
    have u₂ := hq c i
    rw [ep] at u₁
    rw [eq] at u₂
    exact (e.not_gt ((u₂.2.trans (earlier ((hs c).1 i) ((h c).1 i) v)).trans_lt u₁.1)).elim
  exact ⟨fun e => reverse b (direct a e) (fun v => e.ne (congrArg _ v)),
    fun e => reverse a (direct b e) (fun v => e.ne (congrArg _ v))⟩

theorem exact_alignment (hs : Reports L R) (h : Feasible L R X u) (o : Ω) :
    Aligned L X u ↔ Coherent L X := by
  refine ⟨infer_order hs h, ?_⟩
  intro hc t ht ht'
  obtain ⟨p,hp⟩ := rounding (hs o).1 (hs o).2 (h o) ht ht'
  refine ⟨p, fun a i => ?_⟩
  have he := hp i
  have hh : 0 < X i (p i) := by linarith [he.1,he.2]
  have eq : pre (L a i) (X i) (p i) = pre (L o i) (X i) (p i) := by
    refine sum_congr rfl fun k _ => ?_
    rcases ((h o).1 i k).eq_or_lt with e|e
    · simp [← e]
    simp [hc a o i k (p i) e hh]
  unfold Hits
  rw [eq]
  exact he

theorem support_order (hs : Reports L R) (h : Feasible L R X u) (g : Linked L R o) :
    Coherent L X := by
  apply infer_order hs h
  intro t ht ht'
  obtain ⟨p,_,hp⟩ := simultaneous hs h g ht ht'
  exact ⟨p,hp⟩

end Marriage
