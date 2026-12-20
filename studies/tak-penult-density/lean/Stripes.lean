import Grid

namespace Penults
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

variable {p q z : Cell n} {T : Finset (Cell n)} {r : ℕ}

def Stripe (p : Cell n) := p.2.val%3=0 ∧
  if p.2.val%6=0 then p.1.val+2<n else 2≤p.1.val
def seed (n : ℕ) := univ.filter (Stripe (n:=n))

def Near (r : ℕ) (p : Cell n) := p.2.val ≤ r+1 ∧ r ≤ p.2.val+1 ∧
  if r%6=0 then p.1.val+1<n else 0<p.1.val

theorem Stripe.near (s : Stripe p) : Near p.2.val p := by
  unfold Near
  unfold Stripe at s
  split_ifs at * <;> omega
theorem Stripe.adjacent (s : Stripe p) (e : Adj p q) : Near p.2.val q := by
  unfold Near
  unfold Stripe at s
  unfold Adj at e
  split_ifs at * <;> omega

theorem stripe_path (h : Path (grid n) (insert z (seed n)) p q) :
    p=z ∧ q=z ∨ ∃ r : ℕ, r%3=0 ∧ Near r p ∧ Near r q ∧ (q=z ∨ q.2.val=r) := by
  induction h with
  | start e =>
    rcases mem_insert.mp e with t|t
    · exact .inl ⟨t,t⟩
    have m := (mem_filter.mp t).2
    exact .inr ⟨_,m.1,m.near,m.near,.inr rfl⟩
  | @step a b _ g m ih =>
    rw [grid_adj] at g
    rcases mem_insert.mp m with eqn|t
    · subst b
      rcases ih with h|⟨r,u,v,w,f⟩
      · exact .inl ⟨h.1,rfl⟩
      rcases f with t|t
      · subst a
        exact .inr ⟨r,u,v,w,.inl rfl⟩
      rename_i old
      have old' := old.right
      rcases mem_insert.mp old' with j|j
      · subst a
        exact .inr ⟨r,u,v,w,.inl rfl⟩
      subst r
      exact .inr ⟨_,u,v,(mem_filter.mp j).2.adjacent g,.inl rfl⟩
    have s := (mem_filter.mp t).2
    rcases ih with ⟨ep,ea⟩|⟨r,u,v,w,_⟩
    · subst a
      subst p
      exact .inr ⟨_,s.1,s.adjacent ((grid n).symm g),s.near,.inr rfl⟩
    have e : b.2.val=r := by
      have h1 := s.1
      unfold Adj at g
      unfold Near at w
      omega
    subst r
    exact .inr ⟨_,u,v,s.near,.inr rfl⟩

theorem seed_safe (hn : 4≤n) : Safe (grid n) (seed n) := by
  have single (z : Cell n) : ¬Win (grid n) (insert z (seed n)) := by
    rintro ⟨a,b,o,h⟩
    rw [grid_opp,Opp] at o
    rcases stripe_path h with ⟨rfl,rfl⟩|⟨r,_,l,t,_⟩
    · omega
    unfold Near at l t
    split_ifs at l t <;> omega
  refine ⟨?_,single⟩
  rintro ⟨a,b,o,h⟩
  have e := single a
  rw [insert_eq_of_mem h.left] at e
  exact e ⟨a,b,o,h⟩

theorem bridge {x y : Fin n} (hx : 2≤x.val) (hx' : x.val+2<n)
    (hy : y.val%3=0) (hy' : y.val+3<n) (s : seed n ⊆ T)
    (u : (x,⟨y.val+1,by omega⟩) ∈ T) (v : (x,⟨y.val+2,by omega⟩) ∈ T) :
    Win (grid n) T := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨n-1,by omega⟩
  let j : Fin n := ⟨y.val+1,by omega⟩
  let k : Fin n := ⟨y.val+2,by omega⟩
  let w : Fin n := ⟨y.val+3,hy'⟩
  have hb : b.val+1=n := Nat.sub_add_cancel (by omega)
  have lo : a≤x := Fin.le_def.mpr (Nat.zero_le _)
  have hi : x≤b := by omega
  have L (r : Fin n) (h : r.val%6=0) : Path (grid n) T (a,r) (x,r) := by
    apply row_path r a x lo
    intro i _ t
    apply s
    simp only [seed,Stripe,mem_filter,mem_univ,true_and,ite_eq_left h]
    omega
  have R (r : Fin n) (h : r.val%6=3) : Path (grid n) T (x,r) (b,r) := by
    apply row_path r x b hi
    intro i t _
    apply s
    have f : r.val%6≠0 := by omega
    simp only [seed,Stripe,mem_filter,mem_univ,true_and,ite_eq_right f]
    omega
  have vertical (l : (x,y)∈T) (r : (x,w)∈T) : Path (grid n) T (x,y) (x,w) := by
    have e (i j : Fin n) (t : i.val+1=j.val) : (grid n).adj (x,i) (x,j) :=
      .inl ⟨rfl,.inl t⟩
    exact (((Path.start l).step (e y j rfl) u).step (e j k rfl) v).step (e k w rfl) r
  have f : w.val=y.val+3 := rfl
  by_cases t : y.val%6=0
  · have left := L y t
    have right := R w (by omega)
    exact ⟨(a,y),(b,w),grid_opp.mpr (.inl ⟨rfl,hb⟩),
      (left.join (vertical left.right right.left)).join right⟩
  have left := L w (by omega)
  have right := R y (by omega)
  exact ⟨(a,w),(b,y),grid_opp.mpr (.inl ⟨rfl,hb⟩),
    (left.join (vertical right.left left.right).reverse).join right⟩

theorem omit_pair {x y : Fin n} (hx : 2≤x.val) (hx' : x.val+2<n)
    (hy : y.val%3=0) (hy' : y.val+3<n) (s : seed n ⊆ T)
    (p : Safe (grid n) T) :
    (x,⟨y.val+1,by omega⟩) ∉ T ∧ (x,⟨y.val+2,by omega⟩) ∉ T := by
  constructor
  · intro u
    apply p.2 (x,⟨y.val+2,by omega⟩)
    exact bridge hx hx' hy hy' (s.trans (subset_insert _ _))
      (mem_insert_of_mem u) (mem_insert_self _ _)
  intro v
  apply p.2 (x,⟨y.val+1,by omega⟩)
  exact bridge hx hx' hy hy' (s.trans (subset_insert _ _))
    (mem_insert_self _ _) (mem_insert_of_mem v)

def fringe (n : ℕ) := univ.filter fun x : Fin n => x.val<2 ∨ n≤x.val+2
def spaced (n : ℕ) := univ.filter fun y : Fin n => y.val%3=0
def lastTwo (n : ℕ) := univ.filter fun y : Fin n => n≤y.val+2

theorem stripe_region (s : seed n ⊆ T) (p : Safe (grid n) T) :
    T ⊆ (fringe n ×ˢ univ) ∪ (univ ×ˢ (spaced n ∪ lastTwo n)) := by
  rintro ⟨x,y⟩ m
  simp only [mem_union,mem_product,fringe,spaced,lastTwo,mem_filter,mem_univ,true_and,and_true]
  by_contra e
  let r : Fin n := ⟨3*(y.val/3),by omega⟩
  have g : r.val=3*(y.val/3) := rfl
  have h := omit_pair (x:=x) (y:=r) (by omega) (by omega) (by omega) (by omega) s p
  rcases (show y.val=r.val+1 ∨ y.val=r.val+2 by omega) with t|t
  · apply h.1
    convert m using 2
    exact Fin.ext t.symm
  apply h.2
  convert m using 2
  exact Fin.ext t.symm

theorem fringe_size : (fringe n).card ≤ 4 := by
  rw [← card_range 4]
  refine card_le_card_of_injOn (fun x : Fin n => if x.val<2 then x.val else n+1-x.val) ?_ ?_
  · intro x h
    simp only [mem_coe,fringe,mem_filter,mem_univ,true_and] at h
    rw [mem_coe,mem_range]
    dsimp only
    split <;> omega
  intro x h y m e
  dsimp only at e
  simp only [mem_coe,fringe,mem_filter,mem_univ,true_and] at h m
  split_ifs at e <;> omega

theorem last_size : (lastTwo n).card ≤ 2 := by
  rw [← card_range 2]
  refine card_le_card_of_injOn (fun x : Fin n => n-1-x.val) ?_ ?_
  · intro x h
    simp only [mem_coe,lastTwo,mem_filter,mem_univ,true_and] at h
    rw [mem_coe,mem_range]
    dsimp only
    omega
  intro x _ y _ e
  dsimp only at e
  omega

theorem spaced_size : (spaced n).card ≤ (n+2)/3 := by
  rw [← card_range ((n+2)/3)]
  refine card_le_card_of_injOn (fun x : Fin n => x.val/3) ?_ ?_
  · intro x _
    rw [mem_coe,mem_range]
    dsimp only
    omega
  intro x h y m e
  dsimp only at e
  simp only [mem_coe,spaced,mem_filter,mem_univ,true_and] at h m
  omega

theorem seed_extension (hn : 4≤n) :
    ∃ T, Penult (grid n) T ∧ T.card ≤ n*((n+2)/3)+6*n := by
  have full := grid_full (show 0<n by omega)
  obtain ⟨T,s,p⟩ := extend full (seed_safe hn)
  refine ⟨T,p,?_⟩
  have e := (card_le_card (stripe_region s (p.safe full))).trans (card_union_le _ _)
  rw [card_product,card_product,card_fin] at e
  have f := (card_union_le (spaced n) (lastTwo n)).trans (Nat.add_le_add spaced_size last_size)
  have t := e.trans (Nat.add_le_add (Nat.mul_le_mul_right n fringe_size)
      (Nat.mul_le_mul_left n f))
  rw [Nat.mul_add] at t
  omega

end
end Penults
