import Joins
namespace OddGrids

variable {r s k l : ℤ}

theorem normalGlue (hr : k ≤ r) (hs : 0 < s) (hk : 0 < k) (hl : s ≤ l)
    {a b c : Mask} {d : Port}
    (ds : Stops d.side (r+l-k)) (dc : Stops d.cap (r+s))
    (e : Can (r+s) (r+l-k) (normal (r-k) (rise r (s+k) a)) (normal s shut)
      (normal (r-k) (slide k c)) d) :
    Can (r+s+k) (r+s+l) (normal r a) (normal s b) (normal r c) d := by
  apply glue (c:=c) hr hs hk hl _ _ _ ds dc e
  · intro i; rfl
  · intro i; rfl
  · intro i
    simp only [normal,slide]; split <;> grind

theorem peelR (hr : k ≤ r) (hs : 0 < s) (hk : 0 < k) (hl : s ≤ l)
    (prev : Possible (r-k) s k (l-s)) : Possible r s k l := by
  intro a b c
  obtain ⟨z,hz,q⟩ := prev (rise r (s+k) a) shut (slide k c)
  rw [show r-k+s+k=r+s by omega,show r-k+s+(l-s)=r+l-k by omega] at q
  rw [show (r-k)*s-k*(l-s)=r*s-k*l by ring] at hz
  exact ⟨z,hz,normalGlue hr hs hk hl (by simp [Stops,loose,shut])
    (fun i hi => hz i (by omega)) q⟩

def prefixAll (k : ℤ) (z : Mask) : Mask := fun i => i<k ∨ z (i-k)

theorem peelB (hr : 0 < r) (hs : k ≤ s) (hk : 0 < k) (hl : r ≤ l)
    (hd : 0 ≤ r*s-k*l) (prev : Possible r (s-k) k (l-r)) : Possible r s k l := by
  intro a b c
  obtain ⟨z,hz,q⟩ := prev shut (rise s (r+k) b) c
  rw [show r+(s-k)+k=s+r by omega,show r+(s-k)+(l-r)=s+l-k by omega] at q
  rw [show r*(s-k)-k*(l-r)=r*s-k*l by ring] at hz
  refine ⟨prefixAll k z,?_,?_⟩
  · intro i hi hu
    rcases hu with he|he
    · omega
    · exact hz _ (by omega) he
  · rw [add_comm r s]
    apply Can.mirror
    apply glue (c:=shut) hs hr hk hl _ _ _ _ _ q.mirror
    · simp [loose,shut]
    · simp [loose,shut]
    · intro i
      simp only [loose,prefixAll,shut]; split <;> grind
    · intro i hi; simp [normal]; omega
    · intro i hi; simp [normal]; omega

theorem peelH (hr : l ≤ r) (hs : 0 < s) (hk : s ≤ k) (hl : 0 < l)
    (prev : Possible (r-l) s (k-s) l) : Possible r s k l := by
  intro a b c
  obtain ⟨z,hz,q⟩ := prev (flipMask (slide l (flipMask a))) (flipMask shut)
    (flipMask (rise r (s+l) (flipMask c)))
  rw [show r-l+s+(k-s)=r+k-l by omega,show r-l+s+l=r+s by omega] at q
  rw [show (r-l)*s-(k-s)*l=r*s-k*l by ring] at hz
  refine ⟨z,fun i hi => hz i (by omega),?_⟩
  have q' := q.rotate
  simp only [normal_turn,show ∀ m, flipMask (flipMask m) = m from by
    intro m; funext i; simp [flipMask]] at q'
  have u := normalGlue (b:=flipMask b) hr hs hl hk
    (fun i hi => hz i (by omega)) (by simp [Stops,Port.turn,loose,shut]) q'
  have v := u.rotate
  simp only [normal_turn,show ∀ m, flipMask (flipMask m) = m from by
    intro m; funext i; simp [flipMask]] at v
  exact v

end OddGrids
