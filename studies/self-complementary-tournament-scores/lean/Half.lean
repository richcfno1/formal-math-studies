import Ticket
namespace Score
noncomputable section

theorem dn_split (w : W) (j : ℕ) (hj : j ≤ dn w) : ∃ a b : W, w = a++b ∧ dn a = j := by
  induction w generalizing j with
  | nil => exact ⟨[],[],rfl,Nat.eq_zero_of_le_zero hj |>.symm⟩
  | cons c w ih =>
    cases c with
    | true =>
      obtain ⟨a,b,rfl,h⟩ := ih j hj
      exact ⟨true::a,b,rfl,h⟩
    | false =>
      cases j with
      | zero => exact ⟨[],_,rfl,rfl⟩
      | succ j =>
        obtain ⟨a,b,rfl,h⟩ := ih j (Nat.le_of_succ_le_succ hj)
        exact ⟨false::a,b,rfl,congrArg Nat.succ h⟩

theorem draw_prefix (a b : W) :
    (dn a).choose 2 ≤ ((draw 0 (a++b)).take (dn a)).sum ↔ 0 ≤ area a := by
  rw [draw_add,List.take_left' (draw_len a 0)]
  have p := draw_sum a 0
  simp only [Nat.cast_zero,zero_mul,add_zero] at p
  omega

theorem half_draw {w : W} {m : ℕ} (bw : Bal w) (len : w.length = 2*m) :
    Half m (draw 0 w) ↔ Good w := by
  have d := slice_index bw len
  constructor
  · intro h x y e _
    rw [e] at d
    rw [dn_add] at d
    have t := h.2.2.2 (dn x) (by omega)
    rw [e] at t
    exact (draw_prefix x y).mp t
  · intro h
    refine ⟨(draw_len w 0).trans d,draw_sorted w 0,?_,?_⟩
    · intro i hi
      simpa only [Nat.zero_add,up_bal bw,d] using (draw_range w 0 i hi).2
    · intro j hj
      obtain ⟨a,b,e,k⟩ := dn_split w j (by omega)
      rw [e,← k,draw_prefix]
      exact all_good bw h a b e

theorem half_count (n : ℕ) : count Good n = A n := by
  let f : Slice Good n → {s : List ℕ // Half n s} :=
    fun w => ⟨draw 0 w.1,(half_draw w.2.2.1 w.2.1).mpr w.2.2.2⟩
  have h : Function.Bijective f := by
    constructor
    · intro x y e
      exact Subtype.ext (draw_inj (x.2.1.trans y.2.1.symm) (k:=0) (congrArg Subtype.val e))
    · rintro ⟨s,hs⟩
      obtain ⟨w,hw,d⟩ := draw_onto s 0 n hs.2.1 (fun i hi => by
        simpa using hs.2.2.1 i hi)
      have hdn := draw_len w 0
      rw [d,hs.1] at hdn
      have ul := up_len w
      have len : w.length = 2*n := by omega
      have b : Bal w := by unfold Bal;have := measure w;omega
      have g := (half_draw b len).mp (by rw [d]; exact hs)
      exact ⟨⟨w,len,b,g⟩,Subtype.ext d⟩
  exact Nat.card_congr (Equiv.ofBijective f h)

theorem init_count : count Good 0 = 1 := by
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩,⟨⟨[],rfl,bal_nil,?_⟩⟩⟩
  · intro w v
    exact Subtype.ext ((List.eq_nil_of_length_eq_zero w.2.1).trans
      (List.eq_nil_of_length_eq_zero v.2.1).symm)
  · intro x y e _
    simp at e
    simp [e.1,area]

end
end Score
