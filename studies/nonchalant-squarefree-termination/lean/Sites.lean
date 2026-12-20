import Run
namespace Nonchalant
open List

/-- If two insertions at different gaps agree, the first letter inserted
equals the next letter already present, creating a square. -/
theorem distinct_gap {u : Word} {p q : Nat} {a b : Letter} (t : Allowed u p a)
    (l : p<q) (k : q≤u.length) : ins u p a≠ins u q b := by
  induction u generalizing p q with
  | nil => simp at k;omega
  | cons x u ih =>
    cases q with
    | zero => omega
    | succ q =>
      simp only [length_cons,Nat.succ_le_succ_iff] at k
      cases p with
      | zero =>
        intro e
        change a::x::u=x::ins u q b at e
        have f := (cons.inj e).1
        subst x
        exact t.2 [a] (by simp) ⟨[],u,rfl⟩
      | succ p =>
        change x::ins u p a ≠ x::ins u q b
        intro e
        have g : Allowed u p a := by
          refine ⟨by omega,t.2.part ?_⟩
          exact ⟨[x],[],by rw [append_nil];rfl⟩
        exact ih g (by omega) k (cons.inj e).2

def site (i : Nat) := 87+245*i

theorem many {w : Word} {m : Nat}
    (f : ∀ i<m, site i<w.length ∧ SF (ins w (site i) 1)) :
    AtLeast (Internal w) m := by
  refine ⟨(range m).map (fun i => ins w (site i) 1),?_,by simp,?_⟩
  · rw [nodup_iff_pairwise_ne,pairwise_map,pairwise_iff_getElem]
    intro i j hi hj h
    rw [length_range] at hi hj
    simp only [getElem_range]
    exact distinct_gap ⟨Nat.le_of_lt (f i hi).1,(f i hi).2⟩
      (by unfold site;omega) (Nat.le_of_lt (f j hj).1)
  · intro v h
    obtain ⟨i,l,rfl⟩ := mem_map.mp h
    have k := f i (mem_range.mp l)
    exact ⟨site i,1,by unfold site;omega,k.1,⟨Nat.le_of_lt k.1,k.2⟩,rfl⟩

set_option maxRecDepth 8192
theorem patch (x : Letter) : ins (block x true) 38 1=block x false := by
  have t : ins (tile 10) 38 1=tile 0 := by decide
  change ins (tile 10++body (pattern x).tail) 38 1=tile 0++body (pattern x).tail
  rw [insert_left _ _ (by decide),t]

theorem output_patch {w : Word} {i : Nat} (h : i<w.length) :
    ∃ s : Seq, s.map Prod.fst=w ∧ ins (output (holes w)) (38+245*i) 1=output s := by
  induction w generalizing i with
  | nil => simp at h
  | cons x w ih =>
    change ∃ s : Seq, s.map Prod.fst=_ ∧ ins (output ((x,true)::holes w)) _ 1=output s
    rw [output_cons]
    cases i with
    | zero =>
      refine ⟨(x,false)::holes w,by rw [map_cons,(decoded w).1],?_⟩
      rw [insert_left _ _ (by rw [block_size];omega),patch,output_cons]
    | succ i =>
      obtain ⟨s,g,e⟩ := ih (by simp at h;exact h)
      refine ⟨(x,true)::s,by rw [map_cons,g],?_⟩
      rw [show 38+245*(i+1)=(block x true).length+(38+245*i) by rw [block_size];omega,
        insert_right,e,output_cons]

theorem site_free {w : Word} (s : SF w) {i : Nat} (l : i<w.length) :
    SF (ins (seed w) (site i) 1) := by
  obtain ⟨v,e,t⟩ := output_patch l
  have g := board_free (s:=v) (by rw [e];exact s)
  rw [board_output] at g
  have h : (tile 11).length=49 := by decide
  rw [seed,board_output,show site i=(tile 11).length+(38+245*i) by unfold site;omega,
    insert_right,insert_left _ _ (by rw [output_size];omega),t]
  exact g

theorem seed_many {w : Word} (s : SF w) : AtLeast (Internal (seed w)) w.length :=
  many (fun i h => ⟨by rw [seed_size];unfold site;omega,site_free s h⟩)

theorem prefix_many {w : Word} (s : SF w) {m n : Nat} (a : m≤w.length)
    (lo : 245*m≤n+157) (hi : n≤(seed w).length) :
    AtLeast (Internal ((seed w).take n)) m := by
  apply many
  intro i l
  have g : site i<((seed w).take n).length := by rw [length_take];unfold site;omega
  refine ⟨g,?_⟩
  have t := site_free (i:=i) s (by omega)
  have e := insert_left ((seed w).take n) ((seed w).drop n) (Nat.le_of_lt g) 1
  rw [take_append_drop] at e
  rw [e] at t
  exact t.part ⟨[],(seed w).drop n,rfl⟩
end Nonchalant
