import Bad

open Finset
namespace Canyon

def forms (l : ℕ) (x : Line) : Finset Pair :=
  if l = 0 then {([peak x],x),(x,[peak x])}
  else {([peak x,l],x),([l,peak x],x),(x,[peak x,l]),(x,[l,peak x])}

def mult (l : ℕ) : ℕ := if l = 0 then 2 else 4

def recognize (p : Pair) : ℕ × Line :=
  let smallSide := if 3 ≤ p.1.length then p.2 else p.1
  (match smallSide with | [a,b] => min a b | _ => 0,
   if 3 ≤ p.1.length then p.1 else p.2)

theorem recovers {x : Line} {p : Pair} {l n : ℕ} (h : x ∈ good l n)
    (e : p ∈ forms l x) : recognize p = (l,x) := by
  obtain ⟨_,g,b⟩ := mem_filter.mp h
  by_cases hl : l=0
  · subst l
    simp [forms] at e
    rcases e with rfl|rfl <;> simp [recognize,g]
  simp [forms,hl] at e
  rcases e with rfl|rfl|rfl|rfl <;> simp [recognize,g,min_eq_left b.le,min_eq_right b.le]

theorem forms_le (l : ℕ) (x : Line) : (forms l x).card ≤ mult l := by
  have e : ∀ p r : Pair, ({p,r} : Finset Pair).card ≤ 2 := by
    intro p r
    exact (card_insert_le p {r}).trans (by simp)
  unfold forms mult
  split
  · exact e _ _
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (card_insert_le _ _).trans
  exact Nat.add_le_add_right (e _ _) _

theorem forms_exact {x : Line} {l n : ℕ} (h : x ∈ good l n) :
    (forms l x).card = mult l := by
  obtain ⟨_,g,b⟩ := mem_filter.mp h
  have a : [peak x] ≠ x := by intro e; rw [← e] at g; simp at g
  have c : [peak x,l] ≠ x := by intro e; rw [← e] at g; simp at g
  have d : [l,peak x] ≠ x := by intro e; rw [← e] at g; simp at g
  unfold forms mult
  split
  · exact card_pair (by simp [a])
  rw [card_insert_of_notMem,card_insert_of_notMem,card_pair]
  all_goals simp [c,d,b.ne',b.ne] 

theorem forms_fit {l n : ℕ} {x : Line} (h : x ∈ good l n) :
    forms l x ⊆ rect n := by
  obtain ⟨s,g,b⟩ := mem_filter.mp h
  obtain ⟨p,v⟩ := mem_strips.mp s
  have r : x ≠ [] := by intro t; simp [t] at g
  have z : 1 ≤ peak x := by omega
  intro w hw
  by_cases hl : l = 0
  · subst l
    have e := (single_vol x).trans v
    simp [forms] at hw
    rcases hw with rfl|rfl
    · exact mem_rect.mpr ⟨by simpa [pos] using z,p,by simp,r,by simp [peak],e⟩
    · exact mem_rect.mpr ⟨p,by simpa [pos] using z,r,by simp,by simp [peak],(vol_sym _ _).trans e⟩
  have t : 1 ≤ l := by omega
  have u := (double_vol x l).1.trans v
  have a := (double_vol x l).2.trans v
  simp [forms,hl] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact mem_rect.mpr ⟨by simp [pos,z,t],p,by simp,r,by simp [peak,max_eq_left b.le],u⟩
  · exact mem_rect.mpr ⟨by simp [pos,z,t],p,by simp,r,by simp [peak,max_eq_right b.le],a⟩
  · exact mem_rect.mpr ⟨p,by simp [pos,z,t],r,by simp,by simp [peak,max_eq_left b.le],
      (vol_sym _ _).trans u⟩
  · exact mem_rect.mpr ⟨p,by simp [pos,z,t],r,by simp,by simp [peak,max_eq_right b.le],
      (vol_sym _ _).trans a⟩

def patch (l n : ℕ) := (good l n).biUnion (forms l)
def allPatch (n : ℕ) := (range 3).biUnion fun l => patch l n
def band (l n : ℕ) := (strips l n).biUnion (forms l)

theorem patch_size (l n : ℕ) : (patch l n).card = (good l n).card * mult l := by
  unfold patch
  rw [card_biUnion]
  · exact sum_const_nat fun _ h => forms_exact h
  intro i hi j hj ne
  apply disjoint_left.mpr
  exact fun _ r s => ne (Prod.mk.inj ((recovers hi r).symm.trans (recovers hj s))).2

theorem main_lower (n : ℕ) :
    2*(good 0 n).card + 4*(good 1 n).card + 4*(good 2 n).card ≤ (rect n).card := by
  have g : allPatch n ⊆ rect n := by
    intro w hw
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hw
    obtain ⟨x,hx,u⟩ := mem_biUnion.mp h
    exact forms_fit hx u
  apply le_trans _ (card_le_card g)
  unfold allPatch
  rw [card_biUnion]
  · simp [patch_size,sum_range_succ,mult,Nat.mul_comm]
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro w gi gj
  obtain ⟨x,hx,r⟩ := mem_biUnion.mp gi
  obtain ⟨y,hy,s⟩ := mem_biUnion.mp gj
  exact ne (Prod.mk.inj ((recovers hx r).symm.trans (recovers hy s))).1

theorem band_size (l n : ℕ) : (band l n).card ≤ ways l n * mult l :=
  card_biUnion_le_card_mul _ _ _ fun _ _ => forms_le _ _

end Canyon
