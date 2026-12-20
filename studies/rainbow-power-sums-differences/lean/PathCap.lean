import Folding

noncomputable section
namespace Rainbow
open scoped Classical
open Function


variable {m r n : ℕ}

/-- Maximum number of colours in a permitted word on m+1 sites. -/
def cap (m : ℕ) := (m+1)/2+1

def representative (w : ℕ → Fin r) (j : ℕ) : Fin r :=
  if j=0 then w 0 else if w (2*j-1)=w 0 then w (2*j) else w (2*j-1)

theorem representatives {w : ℕ → Fin r} (hw : Allowed w m) (hs : Covers w m) :
    Surjective (fun j : Fin (cap m) => representative w j.val) := by
  intro a
  have h0 : 0 < cap m := Nat.succ_pos _
  by_cases ha : a=w 0
  · exact ⟨⟨0,h0⟩,by simp [representative,ha]⟩
  obtain ⟨i,hi,he⟩ := hs a
  have hp : i≠0 := fun h => ha (he.symm.trans (congrArg w h))
  let j := (i+1)/2
  have hj : j<cap m := by unfold j cap;omega
  refine ⟨⟨j,hj⟩,?_⟩
  change representative w j=a
  rw [representative,ite_eq_right (by unfold j;omega)]
  rcases (show 2*j-1=i ∨ 2*j=i by unfold j;omega) with hu|hu
  · rw [hu,he,ite_eq_right ha]
  have hd := hw (2*j-1) (by omega)
  rw [show 2*j-1+1=i by omega,he,hu] at hd
  rw [hu,he]
  split
  · rfl
  · exact (hd.resolve_right (by simp_all))

theorem cap_bound {w : ℕ → Fin r} (hw : Allowed w m) (hs : Covers w m) :
    r ≤ cap m := by
  simpa using Fintype.card_le_of_surjective _ (representatives hw hs)

def stripe (m i : ℕ) : Fin (cap m) :=
  ⟨if i ≤ m ∧ i%2=1 then (i+1)/2 else 0,by unfold cap;split <;> omega⟩

theorem stripe_zero (m : ℕ) : (stripe m 0).val=0 := by simp [stripe]

theorem stripe_allowed (m : ℕ) : Allowed (stripe m) m := by
  intro i _
  right
  by_cases he : i%2=0
  · right
    apply Fin.ext
    simp [stripe,he]
  left
  apply Fin.ext
  simp [stripe,show (i+1)%2=0 by omega]

theorem stripe_covers (m : ℕ) : Covers (stripe m) m := by
  intro a
  have ha := a.isLt
  unfold cap at ha
  by_cases he : a.val=0
  · exact ⟨0,Nat.zero_le _,Fin.ext ((stripe_zero m).trans he.symm)⟩
  refine ⟨2*a.val-1,by omega,Fin.ext ?_⟩
  simp only [stripe]
  rw [ite_eq_left (by omega)]
  omega

theorem plus_forces [NeZero n] (hn : 3 ≤ n) : Forces (plus n) (cap (last n)+1) := by
  have : Fact (1<n) := ⟨by omega⟩
  intro c hs hf
  have hu : 3 ≤ cap (last n)+1 := by unfold cap last;omega
  obtain ⟨w,hs,hw,_⟩ := (path_form hs hu).mp hf
  have := cap_bound hw hs
  omega

theorem rb_plus [NeZero n] (hn : 3 ≤ n) : rb (plus n)=2+(n+1)/4 := by
  have hu := rb_of_extremal (stripe_allowed (last n)).fold
    (stripe_covers (last n)).fold (plus_forces hn)
  rw [hu]
  unfold cap last
  omega

end Rainbow
