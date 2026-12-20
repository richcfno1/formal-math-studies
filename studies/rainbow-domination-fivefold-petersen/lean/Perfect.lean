import Capacity

namespace Rainbow

def phase : Fin 10 → Col := ![
  ⟨![R,B,E,E,E],![E,E,R,E,B]⟩,
  ⟨![E,E,B,R,E],![E,R,E,E,B]⟩,
  ⟨![B,E,E,E,R],![E,R,E,B,E]⟩,
  ⟨![E,B,R,E,E],![R,E,E,B,E]⟩,
  ⟨![E,E,E,R,B],![R,E,B,E,E]⟩,
  ⟨![B,R,E,E,E],![E,E,B,E,R]⟩,
  ⟨![E,E,R,B,E],![E,B,E,E,R]⟩,
  ⟨![R,E,E,E,B],![E,B,E,R,E]⟩,
  ⟨![E,R,B,E,E],![B,E,E,R,E]⟩,
  ⟨![E,E,E,B,R],![B,E,R,E,E]⟩]

def idx (j : ℤ) : Fin 10 := ⟨(j%10).toNat,by omega⟩

def tile (j : ℤ) := phase (idx j)

theorem sameTile {i j : ℤ} (h : i%10=j%10) : tile i=tile j := by
  simp [tile,idx,h]

theorem idx_fin (j : Fin 10) : idx j=j := by
  apply Fin.ext
  unfold idx
  simp
  omega

theorem asTile (j : Fin 10) : tile j=phase j := by rw [tile,idx_fin]

def rows : List Row :=
  let I := [E,R,B,X]
  I.flatMap fun a => I.flatMap fun b => I.flatMap fun c => I.flatMap fun d =>
    I.map fun e => ![a,b,c,d,e]

theorem rows_all (u : Row) : u ∈ rows := by
  have S (a : Ink) : a ∈ [E,R,B,X] := by
    obtain ⟨i,j⟩ := a
    cases i <;> cases j <;> decide
  apply List.mem_flatMap.mpr
  refine ⟨_,S (u 0),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨_,S (u 1),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨_,S (u 2),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨_,S (u 3),?_⟩
  apply List.mem_map.mpr
  exact ⟨_,S (u 4),by funext j; fin_cases j <;> rfl⟩

def classified (y : Row) := total y=2 → total (request y)=2 →
  ∃ j : Fin 10, ∀ i : Fin 5, request y i=(phase j).x i ∧ y i=(phase j).y i

instance (y : Row) : Decidable (classified y) := by unfold classified; infer_instance

set_option maxRecDepth 4000 in
theorem library : (rows.all fun y => decide (classified y))=true := by decide +kernel

theorem perfect {c : Col} (h : inside c) (a : total c.x=2) (b : cost c=4) :
    ∃ j : ℤ, c=tile j := by
  have t := (rowLe h).1
  have u := reqBound c.y
  unfold cost at b
  have w : classified c.y := of_decide_eq_true (List.all_eq_true.mp library _ (rows_all c.y))
  obtain ⟨j,g⟩ := w (by omega) (by omega)
  have X : c.x=(phase j).x := ((rowLe h).2 (by omega)).symm.trans (funext fun i => (g i).1)
  have Y : c.y=(phase j).y := funext fun i => (g i).2
  refine ⟨j,?_⟩
  rw [asTile]
  exact congrArg₂ Col.mk X Y

instance (u v : Row) : Decidable (subset u v) := by
  unfold subset includes
  infer_instance

instance (a c b : Col) : Decidable (okay a c b) := by
  unfold okay inside outside
  infer_instance

theorem turn_tile (j : ℤ) : turn (tile j)=tile (j+2) := by
  have H (i : Fin 10) : turn (phase i)=tile (i.val+2) := by
    fin_cases i <;> rfl
  rw [tile,H]
  apply sameTile
  unfold idx
  simp
  omega

theorem tile_cost (j : ℤ) : cost (tile j)=4 := by
  have H (i : Fin 10) : cost (phase i)=4 := by fin_cases i <;> rfl
  exact H _

end Rainbow
