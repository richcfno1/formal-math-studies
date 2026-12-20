import Family

/-! The four parallel classes on a 3 × 3 array. Words record
transversals of the rows, one symbol in each row. -/
namespace Cross
open Finset

abbrev I := Fin 3
abbrev Word := I × I × I
abbrev Cell := I × I

def sym (w : Word) (i : I) : I := if i=0 then w.1 else if i=1 then w.2.1 else w.2.2
def word (f : I → I) : Word := (f 0,f 1,f 2)
theorem sym_word (f : I → I) (i : I) : sym (word f) i = f i := by
  fin_cases i <;> rfl

def const (s : I) : Word := (s,s,s)
theorem sym_const (s i : I) : sym (const s) i = s := by simp [sym,const]
def uses (w : Word) (j : I) : Prop := ∃ i, sym w i = j
def both : Finset Word := univ.filter fun w => (∃ i, sym w i = 0) ∧ (∃ i, sym w i = 1)
def col : Finset Word := {(0,0,0),(1,1,1),(2,2,2)}
def plus : Finset Word := {(0,1,2),(1,2,0),(2,0,1)}
def minus : Finset Word := {(0,2,1),(2,1,0),(1,0,2)}

theorem both_card : both.card = 12 := by decide
theorem six_card : (plus ∪ minus).card = 6 := by decide
theorem all_three (w : Word) (a : uses w 0) (b : uses w 1) (c : uses w 2) :
    w ∈ plus ∪ minus := by
  unfold uses at *
  revert c b a w
  decide

theorem mixed (v w : Word) (a : v ∈ plus) (b : w ∈ minus) : ∃ i, sym v i = sym w i := by
  simp only [plus,minus,mem_insert,mem_singleton] at a b
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;> decide

variable {V : Type} [DecidableEq V]

def row (f : Cell → V) (i : I) := univ.image (fun j : I => f (i,j))
def line (f : Cell → V) (w : Word) := univ.image (fun i : I => f (i,sym w i))
def rows (f : Cell → V) := univ.image (row f)
def plane (f : Cell → V) : Family V :=
  {rows f, col.image (line f), plus.image (line f), minus.image (line f)}

def Affine (F : Family V) := ∃ f : Cell → V, Function.Injective f ∧ F = plane f

theorem four_le (f : Cell → V) : (plane f).card ≤ 4 := by
  unfold plane
  exact le_trans (card_insert_le _ _)
    (Nat.succ_le_succ (le_trans (card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (card_insert_le _ _) (by simp)))))

theorem meet_lines {f : Cell → V} {v w : Word} (a : v ∈ plus) (b : w ∈ minus) :
    ∃ z ∈ line f v, z ∈ line f w := by
  obtain ⟨i,e⟩ := mixed _ _ a b
  exact ⟨f (i,sym v i),mem_image.mpr ⟨i,mem_univ _,rfl⟩,
    mem_image.mpr ⟨i,mem_univ _,by rw [e]⟩⟩

theorem line_size {f : Cell → V} (m : Function.Injective f) (v : Word) :
    (line f v).card = 3 := by
  rw [line, card_image_of_injOn]
  · simp [I]
  · exact fun i _ j _ h => congrArg Prod.fst (m h)

theorem line_inj {f : Cell → V} (m : Function.Injective f) : Function.Injective (line f) := by
  intro v w h
  have d (i : I) : sym v i = sym w i := by
    have x : f (i,sym v i) ∈ line f w := h ▸ (mem_image.mpr ⟨i,mem_univ _,rfl⟩ :
      f (i,sym v i) ∈ line f v)
    obtain ⟨j,_,q⟩ := mem_image.mp x
    have e : j = i := congrArg Prod.fst (m q)
    subst j
    exact congrArg Prod.snd (m q).symm
  exact Prod.ext (d 0) (Prod.ext (d 1) (d 2))

theorem line_const {f : Cell → V} (m : Function.Injective f) {v : Word} {s : I} :
    (∃ z ∈ line f v, z ∈ line f (const s)) → uses v s := by
  rintro ⟨z,a,b⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  obtain ⟨j,_,h⟩ := mem_image.mp b
  exact ⟨i,(congrArg Prod.snd (m h).symm).trans (sym_const _ _)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem plane_valid : Valid 3 (plane (id : Cell → Cell)) := by
  refine ⟨by decide,by decide,?_,?_,?_,?_⟩
  all_goals simp only [plane,mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
  all_goals repeat' apply And.intro
  all_goals try simp only [← not_disjoint_iff]
  all_goals decide +kernel

set_option maxRecDepth 10000 in
theorem plane_score : score (plane (id : Cell → Cell)) = 24 := by decide

theorem counterexample : ¬ Conjecture := by
  intro h
  have q := h Cell 3 _ plane_valid
  rw [plane_score] at q
  exact (by decide : ¬ 24 ≤ Nat.choose (2*3) 3) q

end Cross
