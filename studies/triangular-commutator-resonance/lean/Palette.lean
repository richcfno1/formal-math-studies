import FreeEntries
import Mathlib.Order.Preorder.Chain

noncomputable section
namespace Pinned
open Module LinearMap
variable {I F : Type*} [Field F] [Fintype I] [PartialOrder I]
variable {A B Z : Matrix I I F} {a b : I → F} {i j : I}

open scoped Classical

def Edges (I : Type*) [PartialOrder I] := {p : I × I // p.1 < p.2}

def Solutions (a b : I → F) (Z : Matrix I I F) :=
  {p : Matrix I I F × Matrix I I F // Solves a b Z p.1 p.2}

def readFree (s : Solutions a b Z) (p : Edges I) : F :=
  FreeAt a s.val.1 s.val.2 p.val.1 p.val.2

def assign (t : Edges I → F) : Matrix I I F :=
  Matrix.of (fun i j => if h : i < j then t ⟨(i,j),h⟩ else 0)

theorem free_bijection (hs : Separate a b) (hz : Strict Z) :
    Function.Bijective (readFree : Solutions a b Z → Edges I → F) := by
  constructor
  · intro s t e
    have h (w : Solutions a b Z) : completion a b Z (assign (readFree w)) w.val.1 w.val.2 :=
      ⟨w.property,fun i j hij => by simp [assign,hij,readFree]⟩
    have h1 := h s
    rw [e] at h1
    have he := determined hs h1 (h t)
    exact Subtype.ext (Prod.ext he.1 he.2)
  · intro t
    obtain ⟨A,B,h,g⟩ := fill_free hs hz (assign t)
    refine ⟨⟨(A,B),h⟩,?_⟩
    funext p
    obtain ⟨⟨i,j⟩,hp⟩ := p
    change i < j at hp
    change FreeAt a A B i j = _
    rw [g i j hp]
    simp [assign,hp]

theorem solution_count (hs : Separate a b) (hz : Strict Z) :
    Nat.card (Solutions a b Z) = Nat.card F ^ Nat.card (Edges I) := by
  have : Finite (Edges I) := by unfold Edges; infer_instance
  rw [Nat.card_congr (Equiv.ofBijective _ (free_bijection hs hz)),Nat.card_fun]

def BoundedHeight (I : Type*) [PartialOrder I] (n : ℕ) : Prop :=
  ∀ S : Finset I, IsChain (· ≤ ·) (S : Set I) → S.card ≤ n

theorem level_labels {n : ℕ} (h : BoundedHeight I n) :
    ∃ f : I → Fin n, ∀ i j, i < j → (f i).val < (f j).val := by
  let C (i : I) := Finset.univ.filter fun S : Finset I =>
    IsChain (· ≤ ·) (S : Set I) ∧ ∀ j ∈ S, j < i
  have hc (i) : (C i).Nonempty := ⟨∅,by simp [C]⟩
  choose S hs hm using fun i => (C i).exists_max_image Finset.card (hc i)
  have ci (i) := (Finset.mem_filter.mp (hs i)).2
  have he (i) : IsChain (· ≤ ·) ((insert i (S i) : Finset I) : Set I) := by
    rw [Finset.coe_insert]
    exact (ci i).1.insert (fun j hj _ => Or.inr ((ci i).2 j hj).le)
  have hn (i) : i ∉ S i := fun hx => (lt_irrefl i) ((ci i).2 i hx)
  have ht (i) : (S i).card < n := by
    have := h _ (he i)
    rw [Finset.card_insert_of_notMem (hn i)] at this
    omega
  refine ⟨fun i => ⟨(S i).card,ht i⟩,fun i j hij => ?_⟩
  have hi : insert i (S i) ∈ C j := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,he i,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|g
    · exact hij
    exact ((ci i).2 k g).trans hij
  have := hm j _ hi
  rw [Finset.card_insert_of_notMem (hn i)] at this
  exact this

theorem palette (T : Finset (F × F)) :
    (∃ a b : I → F, (∀ i, (a i,b i) ∈ T) ∧ Onto a b) ↔ BoundedHeight I T.card := by
  constructor
  · rintro ⟨a,b,hT,h⟩ S hs
    apply Finset.card_le_card_of_injOn (fun i => (a i,b i)) (fun i _ => hT i)
    intro i hi j hj he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    by_contra hn
    rcases hs.total hi hj with hle|hle
    · exact (onto_separate h i j (lt_of_le_of_ne hle hn)).elim (· h₁) (· h₂)
    exact (onto_separate h j i (lt_of_le_of_ne hle (Ne.symm hn))).elim (· h₁.symm) (· h₂.symm)
  · intro h
    obtain ⟨f,hf⟩ := level_labels h
    let g := T.equivFin.symm
    refine ⟨fun i => (g (f i)).val.1,fun i => (g (f i)).val.2,
      fun i => (g (f i)).property,onto_iff.mpr ?_⟩
    intro i j hij
    by_contra hh
    push Not at hh
    exact (hf i j hij).ne (congrArg Fin.val
      (g.injective (Subtype.ext (Prod.ext hh.1 hh.2))))

theorem field_threshold (F : Type*) [Field F] [Fintype F] :
    (∃ a b : I → F, Onto a b) ↔ BoundedHeight I ((Fintype.card F)^2) := by
  simpa [sq] using (palette (I := I) (Finset.univ : Finset (F × F)))

end Pinned
