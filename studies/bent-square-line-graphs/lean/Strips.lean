import Extend

/-! A string with just the edge-end K₂,₃. The flags are given from
the free end back to the biclique. The first only marks a future joint. -/
namespace Squares
open Mark

def strip (s : Bool) : List Bool → Mark
  | [] => start s
  | t :: ts => (strip s ts).step t

def Straight (ts : List Bool) : Prop := true ∉ ts.tail

theorem strip_size (s : Bool) (ts : List Bool) :
    Fintype.card (strip s ts).G.V = 7 + 3 * ts.length := by
  induction ts with
  | nil => exact Fintype.card_fin 7
  | cons t ts ih =>
    change Fintype.card ((strip s ts).G.V ⊕ Fin 3) = _
    rw [Fintype.card_sum,Fintype.card_fin,ih,List.length_cons,Nat.mul_add]
    omega

theorem strip_active (s : Bool) (ts : List Bool) : (strip s ts).Active := by
  induction ts with
  | nil => exact start_active s
  | cons t ts ih => exact active_step ih t

theorem strip_more (s t : Bool) (ts : List Bool) :
    Line (strip s (t :: ts)).G ↔ (strip s ts).Free := by
  refine ⟨fun a => ?_,fun a => step_line a t⟩
  obtain ⟨D,w,⟨M⟩⟩ := a.model
  exact ⟨D,w,M.pull (strip s ts).old,clean_old (strip_active s ts) M⟩

theorem strip_free (s : Bool) (ts : List Bool) :
    (strip s ts).Free ↔ true ∉ ts := by
  induction ts with
  | nil => exact ⟨fun _ => by simp,fun _ => start_free s⟩
  | cons t ts ih =>
    constructor
    · rintro ⟨_,_,M,h⟩
      have k := ih.mp ((strip_more s t ts).mp M.line)
      cases t
      · simp [k]
      · exact (dirty_bend (strip_active s ts) M h).elim
    · intro h
      simp only [List.mem_cons,not_or] at h
      cases t
      · exact straight (ih.mpr h.2)
      · exact (h.1 rfl).elim

theorem classification (s : Bool) (ts : List Bool) :
    Line (strip s ts).G ↔ Straight ts := by
  cases ts with
  | nil =>
    obtain ⟨_,_,M,_⟩ := start_free s
    exact ⟨fun _ => by simp [Straight],fun _ => M.line⟩
  | cons t ts =>
    rw [strip_more,strip_free]
    rfl

theorem redundant (s : Bool) (ts : List Bool) (a : true ∈ ts.tail)
    {G : Graph} (e : Induced (strip s ts).G G)
    (j : ¬Function.Surjective e.f) : ¬Line G ∧ ¬Forbidden G := by
  have h : ¬Line (strip s ts).G := fun f => (classification s ts).mp f a
  exact ⟨fun g => h (g.pull e),fun g => h (g.2 _ e j)⟩

end Squares
