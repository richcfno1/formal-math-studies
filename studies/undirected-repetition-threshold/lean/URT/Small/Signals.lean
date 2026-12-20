import URT.Small.Sample

namespace URT.Small

variable {c : Config} {ps : List Plane} {v : Bits} {x y n : Nat}

theorem spread_zero {d : Nat} (i k fuel : Nat)
    (zero : ∀ j, j ≤ k → d.testBit (i+j) = false) :
    (spread d k fuel).testBit i = false := by
  induction fuel generalizing i k with
  | zero => exact zero 0 (by omega)
  | succ f ih =>
    rw [spread]
    split
    · exact zero 0 (by omega)
    rw [Nat.testBit_or, Nat.testBit_shiftRight, ih i _ (fun j hj => zero j (by omega)),
      ih (k-k/2+i) _ (fun j hj => by
        rw [show k-k/2+i+j = i+(k-k/2+j) by omega]
        exact zero _ (by omega))]
    rfl

theorem spread_hit {d a N F i : Nat} (b : i<a)
    (check : spread d N F &&& low a == low a) :
    ∃ j, j ≤ N ∧ d.testBit (i+j)=true := by
  apply Classical.byContradiction
  intro no
  have e := congrArg (fun z : Nat => z.testBit i) (beq_iff_eq.mp check)
  have hz := spread_zero (d:=d) i N F (by
    intro j t
    cases q : d.testBit (i+j)
    · rfl
    exact (no ⟨j,t,q⟩).elim)
  simp [Nat.testBit_and,bit_low,b,hz] at e

theorem markRead {i : Nat} (l : i+3<n) (m : (marks x y n).testBit i = true) :
    (x.testBit i,y.testBit i)=(false,false) ∧ x.testBit (i+1)=true ∧
    y.testBit (i+2)=true ∧ (x.testBit (i+3),y.testBit (i+3))=(false,false) := by
  simp only [marks,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_xor,Nat.testBit_or,
    bit_low,Nat.add_comm 1 i,Nat.add_comm 2 i,Nat.add_comm 3 i,decide_eq_true (by omega : i<n),
    decide_eq_true l] at m
  simp_all

namespace Config

theorem well (h : c.Checked ps) (a : Nat) : c.digits a ≠ (true,true) := by
  have t := h.valid
  simp only [valid,Bool.and_eq_true] at t
  have e := congrArg (fun z : Nat => z.testBit a) (beq_iff_eq.mp t.1.1.1)
  rw [Nat.testBit_and,Nat.zero_testBit] at e
  intro u
  change ((c.digits a).1 && (c.digits a).2)=false at e
  simp [u] at e

theorem followDigit (h : c.Checked ps) (a : Nat) (e : (c.digits a).2=true) :
    (c.digits (a+1)).2=false ∧ (c.digits (a+2)).1=false := by
  have t := h.valid
  simp only [valid,Bool.and_eq_true] at t
  have u := congrArg (fun z : Nat => z.testBit a) (beq_iff_eq.mp t.1.1.2)
  change (c.plane true).testBit a = true at e
  simpa only [digits,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,Nat.add_comm 1 a,
    Nat.add_comm 2 a,Nat.zero_testBit,e,Bool.true_and,Bool.or_eq_false_iff] using u

theorem markerSmall (h : c.Algebra) : 4 ≤ c.marker ∧ c.marker ≤ c.height := by
  unfold height
  have := h.markerBounds
  omega

theorem signals (h : c.Checked ps) (z : c.Fixed v) : Signals (c.T v) c.marker := by
  have m := markerSmall h.alg
  constructor
  · intro i
    obtain ⟨a,_,e⟩ := sample h.alg z i
    rw [← show c.digits a=c.T v i from e 0 (by omega)]
    exact well h a
  · intro i
    obtain ⟨a,_,e⟩ := sample h.alg z i
    rw [← show c.digits a=c.T v i from e 0 (by omega),← e 1 (by omega),← e 2 (by omega)]
    exact followDigit h a
  intro i
  obtain ⟨a,b,e⟩ := sample h.alg z i
  have t := h.valid
  simp only [valid,Bool.and_eq_true] at t
  obtain ⟨j,l,x⟩ := spread_hit b t.1.2
  have := withinSample h.alg a b
  have f := markRead (by omega) x
  refine ⟨j,by omega,?_⟩
  rw [← e j (by omega),Nat.add_assoc i j 1,Nat.add_assoc i j 2,Nat.add_assoc i j 3,
    ← e _ (by omega),← e _ (by omega),← e _ (by omega),
    ← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
  exact f

end Config

end URT.Small
