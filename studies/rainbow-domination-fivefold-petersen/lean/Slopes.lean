import Perfect

namespace Rainbow

def Direction (e : ℤ) := e=1 ∨ e= -1

def fits (i j l : Fin 10) := outside (phase i).x (phase j) (phase l).x →
    (i=idx (j.val-1) ∧ l=idx (j.val+1)) ∨ (i=idx (j.val+1) ∧ l=idx (j.val-1))

instance (i j l : Fin 10) : Decidable (fits i j l) := by unfold fits outside; infer_instance

set_option maxRecDepth 4000 in
theorem triple : ∀ i j l : Fin 10, fits i j l := by decide +kernel

theorem sameIndex (i j : ℤ) (h : idx i=idx j) : i%10=j%10 := by
  have g := congrArg Fin.val h
  unfold idx at g
  simp only at g
  omega

theorem congrIdx (j : ℤ) : (↑(idx j).val:ℤ)=j%10 := by
  unfold idx
  simp
  omega

theorem slopes {i j l : ℤ} (h : outside (tile i).x (tile j) (tile l).x) :
    (i%10=(j-1)%10 ∧ l%10=(j+1)%10) ∨ (i%10=(j+1)%10 ∧ l%10=(j-1)%10) := by
  have c := congrIdx j
  rcases triple (idx i) (idx j) (idx l) h with ⟨u,v⟩|⟨u,v⟩
  · have a := sameIndex _ _ u
    have b := sameIndex _ _ v
    omega
  have a := sameIndex _ _ u
  have b := sameIndex _ _ v
  omega

def diff (u v : Row) : Row := fun j => ((u j).1 && !(v j).1,(u j).2 && !(v j).2)

theorem residue {u v : Row} {c : Col} (h : outside u c v) :
    subset (diff (demand c) u) v ∧ subset (diff (demand c) v) u := by
  constructor <;> intro j <;> have s := h j <;>
    simp [includes,diff,cup,join] at s ⊢ <;> grind

theorem tileDiff (j e : ℤ) (h : Direction e) :
    diff (demand (tile j)) (tile (j-e)).x=(tile (j+e)).x := by
  have g (i : Fin 10) :
      diff (demand (phase i)) (tile (i.val-e)).x=(tile (i.val+e)).x := by
    rcases h with rfl|rfl <;> fin_cases i <;> funext t <;> fin_cases t <;> rfl
  have w := congrIdx j
  rw [sameTile (i:=j-e) (j:=(idx j).val-e) (by omega),
      sameTile (i:=j+e) (j:=(idx j).val+e) (by omega)]
  exact g _

theorem both {u v w : Row} (h : subset u w) (g : subset v w) : subset (cup u v) w := by
  intro i
  have a := h i
  have b := g i
  simp [includes,cup,join] at *
  grind

set_option maxRecDepth 4000 in
theorem separated : ∀ i j : Fin 10, i.val%2=j.val%2 → i ≠ j →
    total (cup (phase i).x (phase j).x)=4 := by decide +kernel

theorem close {w : Row} {i j : ℤ} (h : subset (tile i).x w) (g : subset (tile j).x w)
    (a : i%2=j%2) (b : total w ≤ 3) : i%10=j%10 := by
  by_contra n
  have s := (rowLe (both h g)).1
  have p := congrIdx i
  have q := congrIdx j
  have t := separated (idx i) (idx j) (by omega) (fun e => n (sameIndex _ _ e))
  unfold tile at s
  omega

theorem validTile (j e : ℤ) (h : Direction e) :
    okay (tile (j-e)) (tile j) (tile (j+e)) := by
  have g : ∀ i : Fin 10, okay (tile (i.val-e)) (phase i) (tile (i.val+e)) := by
    rcases h with rfl|rfl <;> decide +kernel
  have w := congrIdx j
  rw [sameTile (i:=j-e) (j:=(idx j).val-e) (by omega),
      sameTile (i:=j+e) (j:=(idx j).val+e) (by omega)]
  exact g _

end Rainbow
