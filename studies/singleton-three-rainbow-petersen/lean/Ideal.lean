import Capacity

namespace Singleton

abbrev Ph := Fin 6

def phase (s : Bool) : Ph → Col := if s then ![
  ⟨![0,3,0,1,0,2],![1,0,2,0,3,0]⟩,
  ⟨![3,0,1,0,2,0],![0,2,0,3,0,1]⟩,
  ⟨![0,1,0,2,0,3],![2,0,3,0,1,0]⟩,
  ⟨![1,0,2,0,3,0],![0,3,0,1,0,2]⟩,
  ⟨![0,2,0,3,0,1],![3,0,1,0,2,0]⟩,
  ⟨![2,0,3,0,1,0],![0,1,0,2,0,3]⟩] else ![
  ⟨![0,2,0,1,0,3],![1,0,3,0,2,0]⟩,
  ⟨![2,0,1,0,3,0],![0,3,0,2,0,1]⟩,
  ⟨![0,1,0,3,0,2],![3,0,2,0,1,0]⟩,
  ⟨![1,0,3,0,2,0],![0,2,0,1,0,3]⟩,
  ⟨![0,3,0,2,0,1],![2,0,1,0,3,0]⟩,
  ⟨![3,0,2,0,1,0],![0,1,0,3,0,2]⟩]

def idx (j : ℤ) : Ph := ⟨(j%6).toNat,by omega⟩

def tile (s : Bool) (j : ℤ) := phase s (idx j)

theorem sameTile {i j : ℤ} {s : Bool} (h : i%6=j%6) : tile s i=tile s j := by
  simp [tile,idx,h]

theorem congrIdx (j : ℤ) : (↑(idx j).val:ℤ)=j%6 := by
  unfold idx
  simp
  omega

theorem idx_fin (j : Ph) : idx j=j := by
  apply Fin.ext
  have := congrIdx j
  omega

theorem asTile (s : Bool) (j : Ph) : tile s j=phase s j := by rw [tile,idx_fin]

theorem turn_tile (s : Bool) (j : ℤ) : turn (tile s j)=tile s (j+1) := by
  have H (i : Ph) : turn (phase s i)=tile s (i.val+1) := by
    cases s <;> fin_cases i <;> rfl
  rw [tile,H]
  apply sameTile
  have := congrIdx j
  omega

theorem sizeX (s : Bool) (j : ℤ) : total (tile s j).x=3 := by
  have H (i : Ph) : total (phase s i).x=3 := by cases s <;> fin_cases i <;> rfl
  exact H _

theorem sizeY (s : Bool) (j : ℤ) : total (tile s j).y=3 := by
  have H (i : Ph) : total (phase s i).y=3 := by cases s <;> fin_cases i <;> rfl
  exact H _

theorem tile_cost (s : Bool) (j : ℤ) : cost (tile s j)=6 := by
  rw [cost,sizeX,sizeY]

theorem complement (s : Bool) (j : ℤ) (r : Fin 6) :
    (tile s j).x r=0 ↔ (tile s j).y r ≠ 0 := by
  have H : ∀ a i t, (phase a i).x t=0 ↔ (phase a i).y t ≠ 0 := by decide +kernel
  exact H _ _ _

def rows : List Row :=
  let I := [0,1,2,3]
  I.flatMap fun a => I.flatMap fun b => I.flatMap fun c => I.flatMap fun d =>
    I.flatMap fun e => I.map fun f => ![a,b,c,d,e,f]

theorem rows_all (u : Row) : u ∈ rows := by
  have S (a : Ink) : a ∈ [0,1,2,3] := by
    fin_cases a <;> decide
  apply List.mem_flatMap.mpr
  refine ⟨_,S (u 0),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨_,S (u 1),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨_,S (u 2),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨_,S (u 3),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨_,S (u 4),?_⟩
  apply List.mem_map.mpr
  exact ⟨_,S (u 5),by funext j; fin_cases j <;> rfl⟩

def classified (y : Row) := total y=3 →
  (∀ i, y i=0 → rev y i ≠ 0 ∧ rot y i ≠ 0 ∧ rev y i ≠ rot y i) →
  ∃ s j, ∀ i, y i=(phase s j).y i

instance (y : Row) : Decidable (classified y) := by unfold classified; infer_instance

set_option maxRecDepth 12000 in
theorem library : (rows.all fun y => decide (classified y))=true := by decide +kernel

theorem goodTile (s : Bool) (j : ℤ) : inside (tile s j) := by
  have H : ∀ a i r, covered ((phase a i).y r) (rev (phase a i).y r)
      (rot (phase a i).y r) ((phase a i).x r) := by decide +kernel
  exact H _ _

theorem core {c : Col} (h : inside c) (a : total c.y=3) :
    ∃ s j, c.y=(tile s j).y ∧ fits (tile s j).x c.x := by
  have t : classified c.y := of_decide_eq_true (List.all_eq_true.mp library _ (rows_all c.y))
  obtain ⟨s,j,e⟩ := t a (by
    intro i z
    have b := h i
    rw [z] at b
    obtain ⟨u,_,_,w,l,_⟩ := covered_triple b
    exact ⟨w,l,u⟩)
  have y : c.y=(tile s j).y := by rw [asTile]; exact funext e
  refine ⟨s,j,y,?_⟩
  intro r z
  have g : (tile s j).y r=0 := by simpa using mt (complement s j r).mpr z
  have u := h r
  have v := goodTile s j r
  rw [y,g] at u
  rw [g] at v
  have H : ∀ x t b w : Ink, covered 0 x t b → covered 0 x t w → b=w := by decide +kernel
  exact H _ _ _ _ u v

theorem perfect {c : Col} (h : inside c) (a : total c.x=3) (b : cost c=6) :
    ∃ s j, c=tile s j := by
  unfold cost at b
  obtain ⟨s,j,Y,X⟩ := core h (by omega)
  have z := (fits_size X).2 ((sizeX s j).trans a.symm)
  exact ⟨s,j,congrArg₂ Col.mk z.symm Y⟩

end Singleton
