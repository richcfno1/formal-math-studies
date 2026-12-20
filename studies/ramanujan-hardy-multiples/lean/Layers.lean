import Seed
namespace DigitsRH
noncomputable section
open Nat

def Core (b k z t n A : ℕ) : Prop :=
  ∃ w D, Block b w A D ∧ b^w ≡ b^4 [MOD t] ∧ A+D < b^w ∧
    Segment b k z (A+D) w ∧ S b (A+D)=2*n

variable {b k z t n A e i : ℕ}

theorem initial (hb : 1<b) (hz : z<b^k) (he : b^e ≡ 1 [MOD t]) (hk : k≤e) :
    ∃ A, Core b k z t (S b z) A ∧ A ≡ z [MOD t] := by
  have l : z < b^e := hz.trans_le (Nat.pow_le_pow_right (by omega) hk)
  obtain ⟨d,h⟩ := Block.exists_rev hb l
  have q := h.extend hb (show e ≤ e+4+e by omega)
  rw [Nat.add_sub_cancel] at q
  have u : z < b^(e+4) := l.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨z,⟨e+4+e,_,q,?_,join_lt u (h.rev.lt hb),?_,?_⟩,Nat.ModEq.refl _⟩
  · rw [pow_add,pow_add]
    simpa using (he.mul_right (b^4)).mul he
  · exact (Segment.zero (by omega : k ≤ e+4) hb).high _ _
  rw [S_split hb u,h.sum hb];omega

theorem liftCore (hb : 1<b) (h : Core b k z t n A) (he : b^e ≡ 1 [MOD t])
    {L L' U U' : ℕ} (l : Block b e L L') (u : Block b e U U')
    (lo : L+U' < b^e) (hi : U+L' < b^e)
    (s : S b (L+U') + S b (U+L') = 2) :
    ∃ X, Core b k z t (n+1) X ∧ X ≡ A+(L+b^4*U) [MOD t] := by
  obtain ⟨w,D,q,g,p,r,a⟩ := h
  have b1 := (l.app q).app u
  have eq : L+b^e*A+b^(e+w)*U+(U'+b^e*(D+b^w*L')) =
      L+U'+b^e*(A+D)+b^(e+w)*(U+L') := by rw [pow_add];ring
  refine ⟨_,⟨e+w+e,_,b1,?_,?_,?_,?_⟩,?_⟩
  · rw [pow_add,pow_add]
    simpa using (he.mul g).mul he
  · rw [eq]; exact join_lt (join_lt lo p) hi
  · rw [eq];exact (r.low lo).high _ _
  · rw [eq,S_split hb (join_lt lo p),S_split hb lo];omega
  rw [pow_add]
  simpa [add_assoc,add_comm,add_left_comm] using
    ((he.mul_right A).add_left L).add ((he.mul g).mul_right U)

theorem layer (hb : 1<b) (h : Core b k z t n A) (he : b^e ≡ 1 [MOD t])
    (ge : 4≤e) (hi : i≤3) :
    (∃ X, Core b k z t (n+1) X ∧ X ≡ A+b^i [MOD t]) ∧
    (∃ X, Core b k z t (n+1) X ∧ X ≡ A+b^(3-i) [MOD t]) := by
  have f := Block.unit hb (show i+1≤e by omega)
  have g := Block.zeros hb e
  have a := f.lt hb
  have c := f.rev.lt hb
  have s : S b (b^i) + S b (b^(e-(i+1))) = 2 := by
    have r (j : ℕ) : S b (b^j)=1 := by simpa [unitSum hb hb] using S_shift hb j 1
    rw [r,r]
  constructor
  · simpa using liftCore hb h he f g (by simpa) (by simpa) (by simpa)
  obtain ⟨X,p,r⟩ := liftCore hb h he g f.rev (by simpa) (by simpa) (by simpa)
  rw [zero_add,←pow_add,show 4+(e-(i+1))=e+(3-i) by omega,pow_add] at r
  exact ⟨X,p,r.trans (Nat.ModEq.add_left A (by simpa using he.mul_right (b^(3-i))))⟩


theorem stack (hb : 1<b) (h : Core b k z t n A) (he : b^e ≡ 1 [MOD t])
    (ge : 4≤e) (hi : i≤3) {j u : ℕ} (hj : j≤u) :
    ∃ X, Core b k z t (n+u) X ∧ X ≡ A+((u-j)*b^i+j*b^(3-i)) [MOD t] := by
  induction u generalizing j with
  | zero =>
    rw [show j=0 by omega];simp only [Nat.sub_zero,zero_mul,add_zero]
    exact ⟨A,h,Nat.ModEq.refl _⟩
  | succ u ih =>
    rcases j with _|j
    · obtain ⟨X,v,r⟩ := ih (j:=0) (by omega)
      obtain ⟨Y,g,f⟩ := (layer hb v he ge hi).1
      refine ⟨Y,g,f.trans ?_⟩
      convert r.add_right (b^i) using 1
      simp;ring
    obtain ⟨X,v,r⟩ := ih (j:=j) (by omega)
    obtain ⟨Y,g,f⟩ := (layer hb v he ge hi).2
    refine ⟨Y,g,f.trans ?_⟩
    convert r.add_right (b^(3-i)) using 1
    rw [Nat.succ_sub_succ_eq_sub];ring

def coin (b : ℕ) := b^2+b+1

theorem assemble (hb : 1<b) (hz : z<b^k) (he : b^e ≡ 1 [MOD t])
    (ge : 4≤e) (hk : k≤e) {x y u v : ℕ} (hx : x≤u) (hy : y≤v) :
    ∃ A, Core b k z t (S b z+u+v) A ∧
      A ≡ z+u+v*b+(b-1)*(coin b*x+b*y) [MOD t] := by
  obtain ⟨D,p,r⟩ := initial hb hz he hk
  obtain ⟨G,h,g⟩ := stack hb p he ge (i:=0) (by decide) hx
  obtain ⟨Y,f,a⟩ := stack hb h he ge (i:=1) (by decide) hy
  refine ⟨Y,f,?_⟩
  have v₁ := g.trans (r.add_right _)
  refine a.trans ((v₁.add_right _).trans ?_)
  apply congrArg (fun n => n%t)
  unfold coin
  norm_num
  have e1 : u-x+x=u := Nat.sub_add_cancel hx
  have e2 : v-y+y=v := Nat.sub_add_cancel hy
  have e3 : b-1+1=b := by omega
  nlinarith only [e1,congrArg (fun t => t*b) e2,
    congrArg (fun t => t*((b^2+b+1)*x+b*y)) e3]

end
end DigitsRH
