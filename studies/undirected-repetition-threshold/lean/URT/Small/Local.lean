import URT.Small.Paint

namespace URT.Small

variable {k i p r a x y n : Nat} {c : Config} {v : Bits} {ps : List Plane}

theorem mirror_hit {g mask q : Nat}
    (l : mask.testBit a=true) (t : mirror ps g mask q = true) :
    ∃ j, j ≤ q ∧ (diff (g+2*j) ps).testBit (a+(q-j))=true := by
  by_cases u : (diff g ps).testBit (a+q) = true
  · exact ⟨0,Nat.zero_le _,by simpa using u⟩
  let d := mask ^^^ (mask &&& (diff g ps >>> q))
  have eq : d.testBit a=true := by
    simp [d,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,l,Nat.add_comm q a,u]
  have v : d≠0 := fun z => by rw [z] at eq; simp at eq
  cases q with
  | zero =>
    rw [mirror] at t
    change (if d=0 then true else false) = true at t
    rw [ite_eq_right v] at t
    contradiction
  | succ q =>
    have q' : mirror ps (g+2) d q=true := by
      rw [mirror] at t
      change (if d=0 then true else mirror ps (g+2) d q) = true at t
      rw [ite_eq_right v] at t
      exact t
    obtain ⟨x,b,m⟩ := mirror_hit eq q'
    refine ⟨x+1,by omega,?_⟩
    rw [show g+2*(x+1)=g+2+2*x by omega,show q+1-(x+1)=q-x by omega]
    exact m
termination_by q

theorem diff_zero {p i : Nat}
    (eq : ∀ z ∈ ps, z.front.testBit i = z.front.testBit (i+p)) :
    (diff p ps).testBit i = false := by
  induction ps with
  | nil => simp [diff]
  | cons z rest ih =>
    have hz := eq z (by simp)
    rw [diff, Nat.testBit_or, ih (fun x hx => eq x (by simp [hx])),
      Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm p i, ← hz]
    simp

namespace Config

theorem mismatch (h : c.Checked ps) (b : a<c.starts)
    (e : ∀ j, j<c.limit+c.height → c.digits (a+j)=c.T v (i+j))
    (m : (diff p ps).testBit (a+x)=true) (l : x+p<c.limit+c.height) :
    c.Y v (i+x) ≠ c.Y v (i+(x+p)) := by
  intro eq
  have t : (diff p ps).testBit (a+x) = false := by
    apply diff_zero
    intro z w
    obtain ⟨paint,corr⟩ := Plane.project h w b e
    rw [Nat.add_assoc,← corr _ (by omega),← corr _ l,eq]
  exact Bool.false_ne_true (t.symm.trans m)

theorem direct (h : c.Checked ps) (z : c.Fixed v) : c.Direct v := by
  intro i p m l t
  obtain ⟨a,b,e⟩ := sample h.alg z i
  have u := List.all_eq_true.mp h.direct p (List.mem_range.mpr l)
  rw [show (p==0)=false by simp [Nat.ne_of_gt m],Bool.false_or] at u
  obtain ⟨j,q,w⟩ := spread_hit b u
  have f := indexLeft (show 0<c.k-2 by have := h.alg.size; omega) _ (show p < (c.k-2)*c.height from l)
  have := c.capSmall p
  apply mismatch h b e w (by omega)
  rw [show i+(j+p)=i+p+j by omega]
  exact t j (by omega)

theorem reverse (h : c.Checked ps) (z : c.Fixed v) (l : r≤p)
    (m : Rev (c.Y v) i p r) : (c.k-2)*r ≤ p := by
  have s := (flows h.alg v).reverse (signals h z) m
  have u := h.alg.size
  have y : c.k+c.marker ≤ c.height := Nat.add_le_add_left h.alg.markerBounds.2 _
  apply Nat.le_of_not_gt
  intro t
  have f : p-r < (c.k-3)*r := by
    rw [show c.k-2=c.k-3+1 by omega,Nat.succ_mul] at t
    omega
  have lim : p<c.limit := Nat.lt_of_lt_of_le t (Nat.mul_le_mul_left _ (by omega))
  let q := (p-r)/(c.k-3)
  have a : q<r := indexLeft (by omega) _ f
  have j := List.all_eq_true.mp h.reverse _ (List.mem_range.mpr
    (Nat.lt_of_lt_of_le f (Nat.mul_le_mul_left _ (Nat.le_of_lt s))))
  let base := i+(r-1-q)
  obtain ⟨w,b,e⟩ := sample h.alg z base
  obtain ⟨d,hq,g⟩ := mirror_hit (show (low c.starts).testBit w=true by rw [bit_low,decide_eq_true b]) j
  change d ≤ q at hq
  change (diff (p-r+1+2*d) ps).testBit (w+(q-d))=true at g
  apply mismatch h b e g (by omega)
  rw [show base+(q-d)=i+(r-1-d) by unfold base; omega,m _ (by omega)]
  exact congrArg (c.Y v) (by unfold base; omega)

theorem safeY (h : c.Checked ps) (z : c.Fixed v) (a : 0<r) (b : r≤p)
    (m : Fwd (c.Y v) i p r ∨ Rev (c.Y v) i p r) : (c.k-2)*r ≤ p := by
  cases m with
  | inl e => exact forward h.alg z (direct h z) (signals h z) e (by omega)
  | inr e => exact reverse h z b e

end Config

end URT.Small
