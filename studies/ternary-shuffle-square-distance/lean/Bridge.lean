import Collapse
namespace Twins
open Finset
variable {u : ℕ → Bool} {r m n M : ℕ} {X : Input r M}

def trim (c : Chain u r) (w : ℕ → ℕ) (j : ℕ) := if c.x j+1<r then w j else 0

theorem trim_eq (c : Chain u r) (w : ℕ → ℕ) (i : Fin (r-1)) :
    degree c (trim c w) i.val = degree c w i.val := by
  unfold degree weight
  congr 1 <;> apply sum_congr rfl <;> intro j h <;> unfold trim
  · by_cases t : c.x j=i.val
    · rw [ite_eq_left (show c.x j+1<r by omega)]
    simp [t]
  · by_cases t : c.y j=i.val
    · have p := c.xy _ (mem_range.mp h)
      rw [ite_eq_left (show c.x j+1<r by omega)]
    simp [t]

theorem edge_le (c : Chain u r) (w : ℕ → ℕ) (j : ℕ) (g : j<c.k) :
    w j ≤ degree c w (c.x j) := by
  have h := single_le_sum (s:=range c.k)
    (f:=fun l => if c.x l=c.x j then w l else 0) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr g)
  rw [ite_eq_left rfl] at h
  exact h.trans (Nat.le_add_right _ _)

theorem bridge (v : Runs X n) (b : 0<M) (h : Copies (v.word u) m) :
    ∃ q : Record u X, q.P.card ≤ n-2*m := by
  obtain ⟨f,g,A,B,D,E,fg⟩ := tidy h
  let a := v.index ∘ f
  let z := v.index ∘ g
  obtain ⟨c,t,T⟩ := compress (u:=u) a z (v.mono.comp A.monotone) (v.mono.comp B.monotone)
    (fun i => v.mono (fg i)) (fun i => v.bound _) E
  let w := fun j => (fibre t j).card
  let d := fun i => ((leftOut f g).filter (fun p => v.index p=i)).card
  obtain ⟨k,l⟩ := split_counts A B D v.index
  have eq (i : Fin (r-1)) : degree c w i.val + d i.val = 2*(X i).val+1 := by
    have x : weight c.k c.x w i.val = (fibre a i.val).card :=
      count_index (fun j => (T j).1) (fun j => (T j).2.1) _
    have y : weight c.k c.y w i.val = (fibre z i.val).card :=
      count_index (fun j => (T j).1) (fun j => (T j).2.2) _
    rw [degree,x,y]
    exact (l i.val).trans (v.size i)
  have sm (j : ℕ) (g : j<c.k) : trim c w j < 2*M := by
    unfold trim
    split
    · rename_i h'
      have L := eq ⟨c.x j,by omega⟩
      dsimp only at L
      have := edge_le c w j g
      omega
    omega
  let q : Record u X := ⟨c,trim c w,d,sm,fun i => by rw [trim_eq]; exact eq i⟩
  refine ⟨q,?_⟩
  have a' : q.P ⊆ (leftOut f g).image v.index := by
    intro i hi
    have hz : d i ≠ 0 := (mem_filter.mp hi).2
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
    obtain ⟨p',pe⟩ := mem_filter.mp hp
    exact mem_image.mpr ⟨p,p',pe⟩
  exact (card_le_card a').trans (card_image_le.trans k.le)

theorem word_lower (t : ℕ) (ht : 0<t) {E : ℕ} (hM : M=2^E) (hE : 700000≤E)
    (g : 86016*t*(2*M) ≤ n) :
    ∃ w : Word n, ∀ m, Copies w m → t ≤ n-2*m := by
  obtain ⟨u,X',h⟩ := hard_inputs t ht hM hE
  obtain ⟨v⟩ := run_exists X' (by omega) g
  refine ⟨v.word u,?_⟩
  intro m' H
  obtain ⟨q,b⟩ := bridge v (by rw [hM]; exact Nat.two_pow_pos _) H
  exact (h q).trans b

end Twins
