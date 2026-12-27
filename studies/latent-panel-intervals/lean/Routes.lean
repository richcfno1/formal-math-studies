import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! A finite version of difference constraints, with a proof that one pass
through the vertices suffices. An empty set of arc lengths means no edge. -/

noncomputable section
namespace Panel
open Finset

variable {ι : Type}

abbrev Arcs (ι : Type) := ι → ι → Finset ℝ

def stitch (s t : Finset ℝ) := s.biUnion fun a => t.image fun b => a+b

theorem stitch_iff {s t : Finset ℝ} {c : ℝ} :
    c ∈ stitch s t ↔ ∃ a ∈ s, ∃ b ∈ t, a+b = c := by simp [stitch]

def close [DecidableEq ι] (g : Arcs ι) : List ι → Arcs ι
  | [],i,j => if i = j then insert 0 (g i j) else g i j
  | k :: ks,i,j => close g ks i j ∪ stitch (close g ks i k) (close g ks k j)

variable [DecidableEq ι] (g : Arcs ι) {i j k : ι} {ks : List ι} {a b : ℝ}

theorem route_cons :
    a ∈ close g (k::ks) i j ↔
    a ∈ close g ks i j ∨ ∃ p ∈ close g ks i k, ∃ q ∈ close g ks k j, p+q = a := by
  rw [close,mem_union,stitch_iff]

theorem stays (h : a ∈ close g ks i j) (v : ι) : a ∈ close g (v::ks) i j :=
  (route_cons g).mpr (.inl h)

theorem direct (h : a ∈ g i j) (vs : List ι) : a ∈ close g vs i j := by
  induction vs with
  | nil => rw [close]; split <;> simp [h]
  | cons v vs ih => exact stays g ih v

theorem loop (v : ι) (vs : List ι) : 0 ∈ close g vs v v := by
  induction vs with
  | nil => simp [close]
  | cons k _ ih => exact stays g ih k

def Clean (f : Arcs ι) : Prop := ∀ i a, a ∈ f i i → 0 ≤ a

def Potential (f : Arcs ι) (x : ι → ℝ) : Prop :=
  ∀ i j a, a ∈ f i j → x j ≤ x i + a

theorem routed {x : ι → ℝ} (h : Potential g x) (vs : List ι) :
    Potential (close g vs) x := by
  induction vs with
  | nil =>
    intro i j a ha
    rw [close] at ha
    split at ha
    next hi =>
      subst i
      rcases mem_insert.mp ha with rfl|ha
      · simp
      · exact h _ _ _ ha
    · exact h _ _ _ ha
  | cons k ks ih =>
    intro i j a ha
    rcases (route_cons g).mp ha with ha|⟨p,hp,q,hq,rfl⟩
    · exact ih _ _ _ ha
    · linarith [ih _ _ _ hp,ih _ _ _ hq]

theorem clean_tail (h : Clean (close g (k::ks))) : Clean (close g ks) :=
  fun i a ha => h i a (stays g ha k)

theorem shorten_in (h : Clean (close g (k::ks))) (ha : a ∈ close g (k::ks) i k) :
    ∃ c ∈ close g ks i k, c ≤ a := by
  rcases (route_cons g).mp ha with ha|⟨p,hp,q,hq,rfl⟩
  · exact ⟨a,ha,le_rfl⟩
  · exact ⟨p,hp,le_add_of_nonneg_right (clean_tail g h _ _ hq)⟩

theorem shorten_out (h : Clean (close g (k::ks))) (ha : a ∈ close g (k::ks) k j) :
    ∃ c ∈ close g ks k j, c ≤ a := by
  rcases (route_cons g).mp ha with ha|⟨p,hp,q,hq,rfl⟩
  · exact ⟨a,ha,le_rfl⟩
  · exact ⟨q,hq,le_add_of_nonneg_left (clean_tail g h _ _ hp)⟩

/-- Splicing two walks never costs extra if the pivot has already been processed
and none of the diagonal entries records a negative walk. -/
theorem splice (h : Clean (close g ks)) (hk : k ∈ ks)
    (ha : a ∈ close g ks i k) (hb : b ∈ close g ks k j) :
    ∃ c ∈ close g ks i j, c ≤ a+b := by
  induction ks generalizing i j a b with
  | nil => simp at hk
  | cons v vs ih =>
    rcases List.mem_cons.mp hk with rfl|hk
    · obtain ⟨p,hp,he⟩ := shorten_in g h ha
      obtain ⟨q,hq,hf⟩ := shorten_out g h hb
      exact ⟨_,(route_cons g).mpr (.inr ⟨_,hp,_,hq,rfl⟩),add_le_add he hf⟩
    have hc := clean_tail g h
    rcases (route_cons g).mp ha with ha|⟨p,hp,q,hq,rfl⟩ <;>
      rcases (route_cons g).mp hb with hb|⟨r,hr,s,hs,rfl⟩
    · obtain ⟨c,ht,he⟩ := ih hc hk ha hb
      exact ⟨_,stays g ht _,he⟩
    · obtain ⟨c,ht,he⟩ := ih hc hk ha hr
      exact ⟨c+s,(route_cons g).mpr (.inr ⟨_,ht,_,hs,rfl⟩),by linarith⟩
    · obtain ⟨c,ht,he⟩ := ih hc hk hq hb
      exact ⟨p+c,(route_cons g).mpr (.inr ⟨_,hp,_,ht,rfl⟩),by linarith⟩
    · obtain ⟨c,ht,he⟩ := ih hc hk hq hr
      exact ⟨p+s,(route_cons g).mpr (.inr ⟨_,hp,_,hs,rfl⟩),by linarith [hc _ _ ht]⟩

end Panel
