import Point
namespace Score
noncomputable section

abbrev Out (r : Bool) (n : ℕ) := Σ j : Fin (n+1), Slice (Accept r) j × First r (n-j)

theorem same_out {r : Bool} {n : ℕ} {a b : Out r n}
    (hv : a.2.1.1 = b.2.1.1) (he : a.2.2.e = b.2.2.e)
    (hy : a.2.2.y = b.2.2.y) (hi : a.2.2.i = b.2.2.i) : a=b := by
  rcases a with ⟨j,v,x⟩
  rcases b with ⟨k,w,y⟩
  change v.1 = w.1 at hv
  have e : j=k := by
    have := congrArg List.length hv
    have := v.2.1
    have := w.2.1
    apply Fin.ext
    omega
  subst k
  have q : x=y := First.same he hy hi
  have z : v=w := Subtype.ext hv
  subst_vars; rfl

def shuffle (r : Bool) (n : ℕ) : Bundle r n → Out r n := fun w =>
  ⟨⟨dn w.v,by have := w.len; have := w.bv.len;omega⟩,
  ⟨w.v,w.bv.len,w.bv,w.gv⟩,
  ⟨w.e,w.u++w.x,w.i,w.p,w.bu.add w.bx,w.hi,by
    simp only [List.length_append];have := w.len;have := w.bv.len;omega,w.test⟩⟩

theorem shuffle_bij (r : Bool) (n : ℕ) : Function.Bijective (shuffle r n) := by
  constructor
  · intro w z h
    have e : w.e=z.e := congrArg (fun t => t.2.2.e) h
    have v : w.v=z.v := congrArg (fun t => t.2.1.1) h
    have y : w.u++w.x=z.u++z.x := congrArg (fun t => t.2.2.y) h
    have i : w.i=z.i := congrArg (fun t => t.2.2.i) h
    have q := pivot_unique w.bu w.pu w.gx z.bu z.pu z.gx y
    exact Bundle.same q.2 e q.1 v i
  · rintro ⟨j,⟨v,len,bv,gv⟩,⟨e,y,i,p,b,hi,h,t⟩⟩
    obtain ⟨u,x,bu,pu,bx,gx,rfl⟩ := pivot r b
    rw [List.length_append] at h
    exact ⟨⟨x,e,u,v,i,bx,gx,p,bu,pu,bv,gv,hi,by omega,t⟩,same_out rfl rfl rfl rfl⟩

theorem pointing (r : Bool) (n : ℕ) :
    conv (count (Accept r)) (K r) n = 2*n*count (Accept r) n := by
  have h := Nat.card_congr ((Equiv.ofBijective (shuffle r n) (shuffle_bij r n)).symm.trans
    (Equiv.ofBijective (join r n) (join_bij r n)))
  unfold Out at h
  rw [card_pairs (Slice (Accept r)) (First r),Nat.card_prod,Nat.card_fin,mul_comm] at h
  exact h

theorem ordinary_point (n : ℕ) :
    conv B (K false) n = 2*n*B n := by
  have g : Accept false = AnyWalk := by funext x; simp [Accept,AnyWalk]
  have t := pointing false n
  rw [g,funext any_count] at t
  exact t

theorem positive_point (n : ℕ) :
    conv (count Good) (K true) n = 2*n*count Good n := by
  have g : Accept true = Good := by funext x; simp [Accept]
  simpa only [g] using pointing true n

end
end Score
