import Game

namespace Penults
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

variable {V : Type} [Fintype V] {G : Board V} {Y T : Finset V} {x y a b : V} {d c : ℕ}

def neighbors (G : Board V) (x : V) := univ.filter (G.adj x)
def cover (G : Board V) (Y : Finset V) :=
  univ.filter fun x => x ∈ G.rim ∨ ∃ y ∈ Y, G.adj y x

@[simp] theorem mem_cover : x ∈ cover G Y ↔ x∈G.rim ∨ ∃ y∈Y, G.adj y x := by
  simp [cover]
theorem neighbor_cover (m : y∈Y) (h : G.adj y x) : x∈cover G Y :=
  mem_cover.mpr (.inr ⟨_,m,h⟩)
variable [DecidableEq V]

theorem cover_insert : cover G (insert x Y) = cover G Y ∪ neighbors G x := by
  ext u
  simp only [mem_cover,mem_insert,mem_union,neighbors,mem_filter,mem_univ,true_and]
  aesop

structure Degree (G : Board V) (d c : ℕ) : Prop where
  interior : ∀ x ∉ G.rim, (neighbors G x).card ≤ d+1
  boundary : ∀ x ∈ G.rim, (neighbors G x \ G.rim).card ≤ c

structure Budget (G : Board V) (T Y : Finset V) (d c : ℕ) : Prop where
  inside : Y ⊆ T
  seen : Y ⊆ cover G Y
  cost : (cover G Y).card + d*(Y ∩ G.rim).card ≤
      G.rim.card + d*Y.card + c*(Y ∩ G.rim).card

theorem Budget.grow (h : Budget G T Y d c) (g : Degree G d c)
    (m : x∈T) (f : x∈cover G Y) (e : x∉Y) : Budget G T (insert x Y) d c := by
  refine ⟨insert_subset m h.inside,?_,?_⟩
  · rw [cover_insert]
    exact insert_subset (mem_union_left _ f) (h.seen.trans subset_union_left)
  rw [cover_insert,card_insert_of_notMem e]
  have cost := h.cost
  by_cases r : x∈G.rim
  · have u : cover G Y ∪ neighbors G x ⊆ cover G Y ∪ (neighbors G x \ G.rim) := by
      intro z hz
      rcases mem_union.mp hz with a|a
      · exact mem_union_left _ a
      by_cases q : z∈G.rim
      · exact mem_union_left _ (mem_cover.mpr (.inl q))
      exact mem_union_right _ (mem_sdiff.mpr ⟨a,q⟩)
    have l := (card_le_card u).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (g.boundary x r) _))
    have nf : x ∉ Y ∩ G.rim := fun t => e (mem_inter.mp t).1
    rw [insert_inter_of_mem r,card_insert_of_notMem nf]
    simp only [Nat.mul_add,Nat.mul_one]
    omega
  · obtain ⟨y,my,adj⟩ := (mem_cover.mp f).resolve_left r
    have l : 1 ≤ (cover G Y ∩ neighbors G x).card :=
      one_le_card.mpr ⟨y,mem_inter.mpr ⟨h.seen my,mem_filter.mpr ⟨mem_univ _,G.symm adj⟩⟩⟩
    have eqn := card_union_add_card_inter (cover G Y) (neighbors G x)
    have u := g.interior x r
    rw [insert_inter_of_notMem r,Nat.mul_add,Nat.mul_one]
    omega

theorem closed_budget (g : Degree G d c) (T : Finset V) :
    ∃ Y, Budget G T Y d c ∧ ∀ x∈T, x∈cover G Y → x∈Y := by
  let A := univ.filter fun Y : Finset V => Budget G T Y d c
  have e : cover G ∅ = G.rim := by ext; simp
  have m : ∅ ∈ A := mem_filter.mpr ⟨mem_univ _,by
    constructor <;> simp [e]⟩
  obtain ⟨Y,my,mx⟩ := exists_max_image A card ⟨∅,m⟩
  have h := (mem_filter.mp my).2
  refine ⟨Y,h,fun x z f => ?_⟩
  by_contra p
  have u := mx (insert x Y) (mem_filter.mpr ⟨mem_univ _,h.grow g z f p⟩)
  rw [card_insert_of_notMem p] at u
  omega

theorem trace_path (h : ∀ z∈T, z∈cover G Y → z∈Y) (e : x∉cover G Y)
    (m : a∈G.rim) (p : Path G (insert y (insert x T)) a b) :
    Path G (insert y T) a y ∨ (b∈Y ∧ Path G (insert y T) a b) := by
  induction p with
  | start t =>
    have f : a∈cover G Y := mem_cover.mpr (.inl m)
    rcases mem_insert.mp t with r|r
    · subst y
      exact .inl (.start (mem_insert_self _ _))
    have u := (mem_insert.mp r).resolve_left (show a≠x by rintro rfl; contradiction)
    exact .inr ⟨h _ u f,.start (mem_insert_of_mem u)⟩
  | @step b z _ g t ih =>
    rcases ih with u|⟨by',q⟩
    · exact .inl u
    have f := neighbor_cover by' g
    rcases mem_insert.mp t with r|r
    · subst z
      exact .inl (q.step g (mem_insert_self _ _))
    have u := (mem_insert.mp r).resolve_left (show z≠x by rintro rfl; contradiction)
    exact .inr ⟨h _ u f,q.step g (mem_insert_of_mem u)⟩

theorem Penult.dominates (p : Penult G T) (full : Win G univ)
    (h : ∀ z∈T, z∈cover G Y → z∈Y) (m : x∉T) : x∈cover G Y := by
  by_contra e
  obtain ⟨y,_,a,b,o,q⟩ := p.reply full m
  apply (p.safe full).2 y
  refine ⟨a,b,o,?_⟩
  rcases trace_path h e (G.ends o).1 q with s|⟨_,s⟩
  · rcases trace_path h e (G.ends o).2 q.reverse with t|⟨_,t⟩
    · exact s.join t.reverse
    exact t.reverse
  exact s

theorem graph_bound (g : Degree G d c) (hd : 1≤d) (p : Penult G T) (full : Win G univ) :
    Fintype.card V + d*(T ∩ G.rim).card ≤
      G.rim.card + d*T.card + c*(T ∩ G.rim).card := by
  obtain ⟨Y,b,h⟩ := closed_budget g T
  have eqn : Y ∩ G.rim = T ∩ G.rim := by
    apply Subset.antisymm (inter_subset_inter b.inside Subset.rfl)
    intro x m
    obtain ⟨t,r⟩ := mem_inter.mp m
    exact mem_inter.mpr ⟨h _ t (mem_cover.mpr (.inl r)),r⟩
  have cov : univ ⊆ cover G Y ∪ (T \ Y) := by
    intro x _
    by_cases e : x∈T
    · by_cases f : x∈Y
      · exact mem_union_left _ (b.seen f)
      exact mem_union_right _ (mem_sdiff.mpr ⟨e,f⟩)
    exact mem_union_left _ (p.dominates full h e)
  have cost := b.cost
  rw [eqn] at cost
  have u := (card_le_card cov).trans (card_union_le _ _)
  rw [card_univ] at u
  have f := Nat.mul_le_mul_right (T \ Y).card hd
  rw [one_mul] at f
  have l : (T \ Y).card + Y.card = T.card := by
    rw [card_sdiff_of_subset b.inside,Nat.sub_add_cancel (card_le_card b.inside)]
  have t := congrArg (d * ·) l
  rw [Nat.mul_add] at t
  omega

end
end Penults
