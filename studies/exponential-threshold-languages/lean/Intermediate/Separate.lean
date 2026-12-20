import Intermediate.Offsets

namespace Variable.Table
open Uniform

variable {c : Table} {f : Paint} {m k : Nat} {u : Bits} {s : States}
    {b g : Kind} {i j r v D : Nat}

theorem proj_perm (h : c.Checked) (b : Kind) (i : Nat) : Perm c.a (c.proj b i) :=
  h.alg.ren_perm.comp (flow_perm h.alg.apos _ _)

theorem drift_hit (h : c.Checked) (ha : 16 ≤ c.a) (tr : Loop c.a m u s)
    (law : Law u) (off : c.Offset f b g i j r) (hi : D ≤ 2*c.a+6)
    (eq : ∀ x, x < c.a → s v (c.proj b i x) = s (v+D) (c.proj g j x)) :
    (c.driftMask f b g).testBit r = true := by
  apply union_hit (j := D%(c.a+1)) (Nat.mod_lt _ (by omega))
  apply run_hit
  intro x hx
  have lx : x < c.a := by omega
  have left := (proj_perm h b i).bound x (by omega)
  have right := (proj_perm h g j).bound x (by omega)
  obtain ⟨t,ht,et⟩ := drift ha tr law v D _ _ hi left right (eq x lx)
  apply union_hit (j := t) (by omega)
  apply union_hit (j := c.proj g j x) (by omega)
  have e : (c.proj g j x + ((D%(c.a+1)+t)%(c.a+1)) + (c.a-2))%(c.a+1) =
      c.proj b i x := by
    have tmp : ∀ a z, (a+(z%(c.a+1))+(c.a-2))%(c.a+1) =
        (a+z+(c.a-2))%(c.a+1) := by
      intro a z
      rw [← Nat.mod_add_mod _ _ (c.a-2), Nat.add_mod_mod, Nat.mod_add_mod]
    rw [Nat.mod_add_mod D _ t,tmp]
    have h1 := congrArg (fun y => (y+(c.a-2))%(c.a+1)) et
    simp only [Nat.mod_add_mod] at h1
    rw [show c.proj b i x+3+(c.a-2)=c.proj b i x+(c.a+1) by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt (show c.proj b i x < c.a+1 by omega)] at h1
    rw [Nat.add_assoc (c.proj g j x) D t] at h1
    exact h1.symm
  rw [e,Nat.testBit_and,off.lhs x _ lx left,off.rhs x _ lx right]
  simp

private theorem fixed {x : Nat} (h : c.Checked) (tr : Loop c.a m u s)
    (off : c.Offset f b g i j r) (hx : x ≤ c.a)
    (eq : ∀ z, z < c.a → s v (c.proj b i z) = s (v+D) (c.proj g j z))
    (quiet : ∀ z, z < c.a →
      (c.leftP f b x).testBit (r+z) = (c.rightP f g x).testBit (r+z)) :
    s v x = s (v+D) x := by
  have l := proj_perm h b i
  have r' := proj_perm h g j
  have same (z : Nat) (hz : z < c.a) : c.proj b i z = x ↔ c.proj g j z = x := by
    have e := quiet z hz
    rw [off.lhs _ _ hz hx,off.rhs _ _ hz hx] at e
    simpa only [beq_iff_eq] using (show (c.proj b i z == x) = true ↔
      (c.proj g j z == x) = true by rw [e])
  obtain ⟨z,hz,ex⟩ := l.onto x hx
  by_cases hz' : z < c.a
  · have e := eq z hz'
    rwa [ex,(same z hz').mp ex] at e
  obtain ⟨y,hy,ey⟩ := r'.onto x hx
  by_cases hy' : y < c.a
  · have e := eq y hy'
    rwa [(same y hy').mpr ey,ey] at e
  obtain ⟨p,hp,ep⟩ := (tr.bij (v+D)).onto _ ((tr.bij v).bound x hx)
  obtain ⟨q,hq,eqp⟩ := r'.onto _ hp
  by_cases hq' : q < c.a
  · have e := eq q hq'
    rw [eqp,ep] at e
    have := l.inj _ _ hq hz (((tr.bij v).inj _ _ (l.bound _ hq) hx e).trans ex.symm)
    omega
  rw [show q=y by omega,ey] at eqp
  rwa [← eqp,eq_comm] at ep

theorem move_hit (h : c.Checked) (ha : 16 ≤ c.a) (size : c.width+1 ≤ 4096)
    (hd : c.d = c.a) (he : c.e = 1) (tr : Loop c.a m u s) (safe : c.Safe m s)
    (off : c.Offset f b g i j r) (pos : 0 < D) (hi : D ≤ 2*c.a+6) (hm : D < m)
    (eq : ∀ x, x < c.a → s v (c.proj b i x) = s (v+D) (c.proj g j x))
    (z : Nat) (hz : z+2 < c.a) : (c.moving f b g z).testBit r = true := by
  apply Classical.byContradiction
  intro bad
  apply no_three ha hd he tr safe v D z pos hi hm hz
  intro l hl
  apply fixed h tr off (by omega) eq
  intro x hx
  apply Classical.byContradiction
  intro ne
  apply bad
  unfold moving
  apply spread_hit (j:=x) (by omega) (by unfold width at size; omega)
  apply union_hit hl
  rw [Nat.testBit_xor]
  exact (show ∀ a b : Bool, a ≠ b → (a ^^ b) = true by decide) _ _ ne

theorem check_hit (h : c.Checked) (ha : 16 ≤ c.a) (tr : Loop c.a m u s)
    (law : Law u) (off : c.Offset f b g i j r) (hi : D ≤ 2*c.a+6)
    (eq : ∀ x, x < c.a → s v (c.proj b i x) = s (v+D) (c.proj g j x)) :
    (c.checkMove f b g).testBit r = true := by
  unfold checkMove
  split
  · exact drift_hit h ha tr law off hi eq
  have hn : 24 ≤ c.a+1 := by omega
  have small (z : Nat) (hz : z < c.a+1) : 8*z/(c.a+1) < 8 :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < c.a+1)).mpr (Nat.mul_lt_mul_of_pos_left hz (by omega))
  let d := D%(c.a+1)
  have dl : d < c.a+1 := Nat.mod_lt _ (by omega)
  apply union_hit (small _ dl)
  apply run_hit
  intro x hx
  have lx : x < c.a := by omega
  let y := c.proj g j x
  let z := c.proj b i x
  have left : z ≤ c.a := (proj_perm h b i).bound x (by omega)
  have right : y ≤ c.a := (proj_perm h g j).bound x (by omega)
  obtain ⟨t,ht,et⟩ := drift ha tr law v D _ _ hi left right (eq x lx)
  have er : (z+3)%(c.a+1)=(y+d+t)%(c.a+1) := by
    rw [et, ← Nat.mod_add_mod (y+d), show (y+d)%(c.a+1) = (y+D)%(c.a+1) from
      Nat.add_mod_mod y D _,Nat.mod_add_mod]
  obtain ⟨u,hu,ez⟩ := sector hn ht er
  apply union_hit hu
  apply union_hit (small y (by omega))
  have eit : (8*y/(c.a+1) + ((8*d/(c.a+1)+u)%8) + 7)%8 = 8*z/(c.a+1) := by
    have lt := small z (by omega)
    rw [← Nat.mod_add_mod _ 8 7,Nat.add_mod_mod,← Nat.add_assoc (8*y/(c.a+1)),← ez,
      Nat.mod_add_mod,Nat.add_assoc,show 1+7=8 from rfl,Nat.add_mod_right,Nat.mod_eq_of_lt lt]
  rw [eit,Nat.testBit_and,Bool.and_eq_true]
  constructor
  · have yes : (c.leftP f b z).testBit (r+x) = true := by rw [off.lhs _ _ lx left]; simp [z]
    apply strip_preserves yes
    intro j v
    apply union_hit (j:=z) (by omega)
    simpa using v
  · have yes : (c.rightP f g y).testBit (r+x) = true := by rw [off.rhs _ _ lx right]; simp [y]
    apply strip_preserves yes
    intro j v
    apply union_hit (j:=y) (by omega)
    simpa using v

structure Separation (c : Table) : Prop where
  size : c.width+1 ≤ 4096
  alphabet : 16 ≤ c.a
  rateD : c.d = c.a
  rateE : c.e = 1
  small : c.q+1 ≤ c.a*(c.a-1)
  large : c.stop ≤ c.q*(2*c.a+6)
  test : ∃ f : Paint, c.colors f = true ∧ ∀ b g, c.compare f b g = true

theorem separated (h : c.Checked) (hs : c.Separation) (tr : Loop c.a m u s)
    (law : Law u) (safe : c.Safe m s) (pos : 0 < D) (hi : D ≤ 2*c.a+6)
    (hm : D < m) (ip : i < b.len c.q) (jp : j < g.len c.q)
    (eq : ∀ x, x < c.a → s v (c.proj b i x) = s (v+D) (c.proj g j x)) : False := by
  obtain ⟨f,colors,chk⟩ := hs.test
  obtain ⟨r,off⟩ := offset h colors hs.size b g ip jp
  have witness := congrArg (fun z : Nat => z.testBit r) (beq_iff_eq.mp (chk b g))
  have a := hs.alphabet
  have mv := move_hit h a hs.size hs.rateD hs.rateE tr safe off pos hi hm eq
  simp only [Nat.testBit_and,off.active,mv 0 (by omega),mv 3 (by omega),mv 6 (by omega),
    check_hit h a tr law off hi eq,Nat.zero_testBit] at witness
  contradiction

end Variable.Table
