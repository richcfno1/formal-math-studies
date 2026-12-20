import Pairing
namespace Tangrams
open List
variable {α : Type} {b q : ℕ}

theorem tabulate (x : List α) (h : x.length = b) :
    ∃ f : Fin b → α, ofFn f = x := by
  subst b
  exact ⟨x.get,ofFn_get x⟩

theorem chunks (w : List α) (hb : 0 < b) :
    ∃ (p : List (Fin b → α)) (t : List α), (p.map ofFn).flatten ++ t = w ∧ t.length < b := by
  by_cases h : b ≤ w.length
  · obtain ⟨f,g⟩ := tabulate (b:=b) (w.take b) (by simp [min_eq_left h])
    obtain ⟨p,t,e,d⟩ := chunks (w.drop b) hb
    refine ⟨f::p,t,?_,d⟩
    rw [map_cons,flatten_cons,append_assoc,e,g,take_append_drop]
  · exact ⟨[],w,rfl,by omega⟩
termination_by w.length
decreasing_by rw [length_drop]; omega

theorem chunks_length (p : List (Fin b → α)) :
    (p.map ofFn).flatten.length = p.length*b := by
  induction p with
  | nil => simp
  | cons f xs h =>
    rw [map_cons,flatten_cons,length_cons,length_append,length_ofFn,h,Nat.add_mul,
      Nat.one_mul,Nat.add_comm b]

/-- Identical pairs of full blocks are left intact. We will recut the rest. -/
theorem blocked (w : List (Fin q)) (hb : 0 < b) :
    ∃ p a r : List (List (Fin q)), p.flatten = w ∧ p.Perm (a ++ a ++ r) ∧
      [] ∉ a ∧ (a ++ a).length ≤ w.length / b ∧ r.flatten.length ≤ (q^b+1)*b := by
  classical
  obtain ⟨p,t,e,d⟩ := chunks w hb
  obtain ⟨u,v,g,nd⟩ := pair_off p
  refine ⟨p.map ofFn ++ [t],u.map ofFn,v.map ofFn ++ [t],?_,?_,?_,?_,?_⟩
  · simpa using e
  · simpa only [map_append,append_assoc] using (g.map ofFn).append_right [t]
  · simp [ofFn_eq_nil_iff,hb.ne']
  · apply (Nat.le_div_iff_mul_le hb).mpr
    have l := g.length_eq
    have a := congrArg length e
    rw [length_append,chunks_length] at a
    simp only [length_append] at l
    rw [length_append,length_map]
    exact (Nat.mul_le_mul_right b (show u.length + u.length ≤ p.length by omega)).trans
      (by omega)
  · have lv := nd.length_le_card
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at lv
    rw [flatten_append,flatten_cons,flatten_nil,append_nil,length_append,chunks_length,
      Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right b lv) d.le

end Tangrams
