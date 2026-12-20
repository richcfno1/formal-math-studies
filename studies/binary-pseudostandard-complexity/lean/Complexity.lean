import Windows
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

namespace SixN
open Finset
open scoped Classical

noncomputable def language (u : Stream) (n : Nat) : Finset (Block n) :=
  univ.filter fun w => ∃ i, w=factor u i n

noncomputable def complexity (u : Stream) (n : Nat) := (language u n).card

noncomputable def row (u : Stream) (n : Nat) (t f : Bool) (cut top : Nat) :=
  ((range (top-cut)) ×ˢ (univ : Finset Bool)).image fun v =>
    window u n t f (cut+1+v.1) v.2

noncomputable def rows (u : Stream) (n : Nat) (B : Size) (H : Bool → Nat) (f : Bool) :=
  row u n false f 0 (B false f) ∪ row u n true f (H f) (B true f)

variable {u : Stream} {n k top cut : Nat} {f t z : Bool} {B : Size} {H : Bool → Nat}

theorem row_bound (u : Stream) (n : Nat) (t f : Bool) (cut top : Nat) :
    (row u n t f cut top).card ≤ (top-cut)*2 := by
  apply Nat.le_trans card_image_le
  rw [card_product,card_range,card_univ,Fintype.card_bool]

theorem row_mem (lo : cut<k) (hi : k≤top) :
    window u n t f k z ∈ row u n t f cut top := by
  refine mem_image.mpr ⟨(k-(cut+1),z),mem_product.mpr ⟨mem_range.mpr ?_,mem_univ _⟩,?_⟩
  · dsimp; omega
  · dsimp; rw [show cut+1+(k-(cut+1))=k by omega]

theorem rows_bound (d : Budget u n B H) (f : Bool) :
    (rows u n B H f).card+2*H f ≤ 2*(B false f+B true f) := by
  unfold rows
  have := d.fit true f
  have l := row_bound u n false f 0 (B false f)
  have r := row_bound u n true f (H f) (B true f)
  have s := card_union_le (row u n false f 0 (B false f)) (row u n true f (H f) (B true f))
  omega

theorem rows_mem (d : Budget u n B H) (lo : 0<k) (hi : k≤B t f) :
    window u n t f k z ∈ rows u n B H f := by
  rw [rows,mem_union]
  by_cases w : k≤H f
  · have v : Match u n f k := fun i ix => d.match_eq f i (by omega)
    rw [v.same_window t z]
    exact Or.inl (row_mem lo (Nat.le_trans w (d.fit false f)))
  cases t
  · exact Or.inl (row_mem lo hi)
  · exact Or.inr (row_mem (by omega) hi)

theorem mem_language {w : Block n} : w ∈ language u n ↔ ∃ i, w=factor u i n := by
  simp [language]

theorem bound (g : Generalized u) (d : Budget u n B H) (hn : 1<n) :
    complexity u n+2≤6*n := by
  have x : language u n ⊆ rows u n B H false ∪ rows u n B H true := by
    intro w hw
    obtain ⟨i,rfl⟩ := mem_language.mp hw
    obtain ⟨p,h,y⟩ := g.long (i+n)
    obtain ⟨t,f,k,z,lo,hi,r⟩ := reach g d hn y h
    rw [r,mem_union]
    cases f
    · exact Or.inl (rows_mem d lo hi)
    · exact Or.inr (rows_mem d lo hi)
  have a := Nat.le_trans (card_le_card x) (card_union_le _ _)
  have b := rows_bound d false
  have c := rows_bound d true
  have v := d.cheap
  simp only [total,both] at v
  unfold complexity
  omega

theorem letters (u : Stream) : complexity u 1≤2 := by
  have h : language u 1 ⊆ (univ : Finset Bool).image (fun z => fun _ : Fin 1 => z) := by
    intro w _
    refine mem_image.mpr ⟨w 0,mem_univ _,?_⟩
    funext j
    exact congrArg w (Subsingleton.elim _ _)
  have y := Nat.le_trans (card_le_card h) card_image_le
  rw [card_univ,Fintype.card_bool] at y
  exact y

/-- Florian and Dvořáková, INTEGERS 17 (2017), A61, Conjecture 2. -/
theorem six_n (g : Generalized u) (hn : 0<n) : complexity u n<6*n := by
  by_cases a : n=1
  · subst n
    have := letters u
    omega
  obtain ⟨_,_,d⟩ := budget g (by omega : 1<n)
  have := bound g d (by omega)
  omega

theorem stronger (g : Generalized u) (hn : 0<n) : complexity u n+2≤6*n := by
  by_cases a : n=1
  · subst n
    have := letters u
    omega
  obtain ⟨_,_,d⟩ := budget g (by omega : 1<n)
  exact bound g d (by omega)

theorem empty_factor (u : Stream) : complexity u 0=1 := by
  have h : language u 0 = {factor u 0 0} := by
    ext v
    rw [mem_language,mem_singleton]
    exact ⟨fun _ => by funext i;exact Fin.elim0 i,fun t => ⟨0,t⟩⟩
  rw [complexity,h,card_singleton]

end SixN
