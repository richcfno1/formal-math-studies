import Seals
namespace Nonchalant
open List

def holes (w : Word) : Seq := w.map (fun x => (x,true))
def intact (w : Word) : Seq := w.map (fun x => (x,false))
def seed (w : Word) := board (holes w)

theorem decoded (w : Word) : (holes w).map Prod.fst=w ∧ (intact w).map Prod.fst=w := by
  simp [holes,intact,map_map,Function.comp_def]

theorem clean (w : Word) : (10 : Tile) ∉ (intact w).flatMap group ++ [12] := by
  have e : ∀ x, (10 : Tile)∉group (x,false) := by decide
  simp [mem_flatMap,intact]
  exact fun x _ => e x

theorem route_split (u v : Seq) (x : Letter) (b : Bool) :
    route (u++(x,b)::v) = (11 :: u.flatMap group) ++ first (x,b) ::
      ((pattern x).tail ++ (v.flatMap group ++ [12])) := by
  simp [group,route,append_assoc]

theorem fill (w z : Word) (x : Letter) (h : SF (w++x::z)) :
    Greedy (board (holes w++(x,true)::intact z))
      (board (holes w++(x,false)::intact z)) := by
  have p := route_path (holes w++(x,true)::intact z)
  have s : SF (board (holes w++(x,false)::intact z)) := by
    apply board_free
    simpa only [map_append,map_cons,(decoded w).1,(decoded z).2] using h
  have n : (10 : Tile)∉(pattern x).tail ++ ((intact z).flatMap group ++ [12]) := by
    have g : ∀ i, (10 : Tile)∉(pattern i).tail := by decide
    rw [mem_append]
    exact fun q => q.elim (g x) (clean z)
  unfold board at s ⊢
  rw [route_split] at p s
  rw [route_split,route_split]
  exact restore p n s

theorem repair (w z : Word) (h : SF (w.reverse++z)) :
    Stops w.length (board (holes w.reverse++intact z)) := by
  induction w generalizing z with
  | nil => exact closed (route_path (intact z)) (clean z)
  | cons x w ih =>
    rw [reverse_cons,append_assoc,singleton_append] at h
    have f := fill w.reverse z x h
    have r := ih (x::z) h
    rw [length_cons,reverse_cons]
    change Stops _ (board (((w.reverse ++ [x]).map _) ++ _))
    rw [map_append,append_assoc]
    exact .step f r

theorem seed_free {w : Word} (s : SF w) : SF (seed w) :=
  board_free (by rw [(decoded w).1];exact s)

theorem finite_seed {w : Word} (s : SF w) : Stops w.length (seed w) := by
  have r := repair w.reverse [] (by simpa)
  simpa [seed,intact] using r

def block (x : Letter) (b : Bool) := body (group (x,b))

def output (s : Seq) : Word := body (s.flatMap group)

theorem board_output (s : Seq) : board s=tile 11++(output s++tile 12) := by
  simp [board,route,body,output]

theorem output_cons (s : Seq) (x : Letter) (b : Bool) :
    output ((x,b)::s)=block x b++output s := by
  simp [block,output,body]

set_option maxRecDepth 8192
theorem block_size (x : Letter) : (block x true).length=245 :=
  (show ∀ i, (block i true).length=245 by decide) x

theorem output_size (w : Word) : (output (holes w)).length=245*w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change (output ((x,true)::holes w)).length=_
    rw [output_cons,length_append,block_size,ih,length_cons]
    omega

theorem seed_size (w : Word) : (seed w).length=245*w.length+98 := by
  rw [seed,board_output,length_append,length_append,output_size]
  have t : (tile 11).length=49 := by decide
  have u : (tile 12).length=49 := by decide
  omega
end Nonchalant
