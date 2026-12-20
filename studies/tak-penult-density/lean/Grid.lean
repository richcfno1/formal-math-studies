import Cover

namespace Penults
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

abbrev Cell (n : ℕ) := Fin n × Fin n
def Adj (p q : Cell n) : Prop :=
  (p.1=q.1 ∧ (p.2.val+1=q.2.val ∨ q.2.val+1=p.2.val)) ∨
  (p.2=q.2 ∧ (p.1.val+1=q.1.val ∨ q.1.val+1=p.1.val))
def Opp (p q : Cell n) : Prop :=
  (p.1.val=0 ∧ q.1.val+1=n) ∨ (p.2.val=0 ∧ q.2.val+1=n)
def middle (n : ℕ) := univ.filter fun a : Fin n => 0<a.val ∧ a.val+1<n
def grid (n : ℕ) : Board (Cell n) where
  adj := Adj
  symm := by intro a b h; unfold Adj at *; omega
  rim := (middle n ×ˢ middle n)ᶜ
  opp := Opp
  ends := by
    intro a b h
    simp only [mem_compl,mem_product,middle,mem_filter,mem_univ,true_and]
    unfold Opp at h
    omega

variable {p q : Cell n} {T : Finset (Cell n)}
@[simp] theorem grid_adj : (grid n).adj p q ↔ Adj p q := Iff.rfl
@[simp] theorem grid_opp : (grid n).opp p q ↔ Opp p q := Iff.rfl
@[simp] theorem rim_iff : p ∈ (grid n).rim ↔
    p.1.val=0 ∨ p.1.val+1=n ∨ p.2.val=0 ∨ p.2.val+1=n := by
  simp only [grid,mem_compl,mem_product,middle,mem_filter,mem_univ,true_and]
  omega

def direction (p q : Cell n) : ℕ :=
  if p.1 < q.1 then 0 else if q.1 < p.1 then 1 else if p.2 < q.2 then 2 else 3

theorem grid_degree : Degree (grid n) 3 1 := by
  constructor
  · intro x _
    rw [← card_range (3+1)]
    apply card_le_card_of_injOn (direction x)
    · intro y _
      rw [mem_coe,mem_range]
      unfold direction
      split_ifs <;> decide
    · intro y hy z hz e
      simp only [mem_coe,neighbors,mem_filter,mem_univ,true_and,grid_adj,Adj] at hy hz
      unfold direction at e
      apply Prod.ext <;> split_ifs at e <;> omega
  · intro x r
    rw [card_le_one]
    intro y hy z hz
    simp only [mem_sdiff,neighbors,mem_filter,mem_univ,true_and,grid_adj,Adj,rim_iff] at hy hz r
    apply Prod.ext <;> omega

theorem middle_size (hn : 2≤n) : (middle n).card = n-2 := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨n-1,by omega⟩
  have e : middle n = ({a,b} : Finset (Fin n))ᶜ := by
    ext x
    simp only [middle,mem_filter,mem_univ,true_and,mem_compl,mem_insert,mem_singleton]
    simp only [Fin.ext_iff,a,b]
    omega
  rw [e,card_compl,Fintype.card_fin,card_pair (by simp only [Ne,Fin.ext_iff,a,b]; omega)]

theorem rim_size (hn : 2≤n) : (grid n).rim.card + 4 = 4*n := by
  change ((middle n ×ˢ middle n)ᶜ).card + 4 = 4*n
  rw [card_compl,card_product,middle_size hn,Fintype.card_prod,Fintype.card_fin]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  have t : (2+k)*(2+k)+4=k*k+4*(2+k) := by ring
  omega

theorem row_path (r i j : Fin n) (e : i≤j)
    (h : ∀ x : Fin n, i≤x → x≤j → (x,r)∈T) : Path (grid n) T (i,r) (j,r) := by
  suffices ∀ k : ℕ, ∀ y : Fin n, y.val=k → i≤y → y≤j → Path (grid n) T (i,r) (y,r) from
    this _ _ rfl e le_rfl
  intro k
  induction k with
  | zero =>
    intro y a b c
    obtain rfl : i=y := by omega
    exact .start (h _ b c)
  | succ k ih =>
    intro y a b c
    by_cases z : i=y
    · subst y
      exact .start (h _ b c)
    let u : Fin n := ⟨k,by omega⟩
    have l : u.val=k := rfl
    exact (ih u l (by omega) (by omega)).step
      (grid_adj.mpr (.inr ⟨rfl,.inl (show u.val+1=y.val from a.symm)⟩)) (h _ b c)

theorem grid_full (hn : 0<n) : Win (grid n) univ := by
  let a : Fin n := ⟨0,hn⟩
  let b : Fin n := ⟨n-1,by omega⟩
  have h : b.val+1=n := Nat.sub_add_cancel hn
  exact ⟨(a,a),(b,a),grid_opp.mpr (.inl ⟨rfl,h⟩),
    row_path a a b (Fin.le_def.mpr (Nat.zero_le _)) (by simp)⟩

theorem lower (hn : 2≤n) (p : Penult (grid n) T) :
    n^2 + 4 + 2*(T ∩ (grid n).rim).card ≤ 3*T.card + 4*n := by
  have h := graph_bound grid_degree (by decide) p (grid_full (by omega))
  rw [Fintype.card_prod,Fintype.card_fin] at h
  rw [sq]
  have := rim_size hn
  omega

theorem empty_safe (hn : 2≤n) : Safe (grid n) ∅ := by
  constructor
  · rintro ⟨_,_,_,p⟩
    simpa using p.left
  · rintro x ⟨a,b,o,p⟩
    have e : a=x := by simpa using p.left
    have f : b=x := by simpa using p.right
    rw [grid_opp,Opp,e,f] at o
    omega

theorem exists_penult (hn : 2≤n) : ∃ T, Penult (grid n) T := by
  obtain ⟨T,_,p⟩ := extend (grid_full (by omega)) (empty_safe hn)
  exact ⟨T,p⟩

theorem no_unit_penult : ¬ ∃ T, Penult (grid 1) T := by
  rintro ⟨T,p⟩
  have e := (p.safe (grid_full (by decide))).2 (0,0)
  apply e
  exact ⟨(0,0),(0,0),grid_opp.mpr (.inl ⟨rfl,rfl⟩),.start (mem_insert_self _ _)⟩

end
end Penults
