import Certificates

noncomputable section
namespace Twos
open scoped Classical


/-- Number k of saved leaves from the four replacement rules. -/
def Pack (r s k : ℕ) : Prop :=
  ∃ a b u v : ℕ, 16*a+8*u+2*v ≤ r ∧ 10*b+u+6*v ≤ s ∧ a+b+u+v=k

/-- An integer test for arbitrary k, without a search over count vectors. -/
def fits (r s k : ℕ) : Prop :=
  if 8*k ≤ r then 16*k ≤ r+8*s
  else if r < 2*k then 10*k ≤ s+4*(r/2)
  else
    let z := (r-2*k)/6
    6*k ≤ s+5*z ∨
      (2*k+6*z+4 ≤ r ∧ z+2 ≤ k ∧ 6*k ≤ s+5*z+1)

theorem packing_test (r s k : ℕ) : Pack r s k ↔ fits r s k := by
  unfold fits Pack
  split
  · constructor
    · rintro ⟨a,b,u,v,hr,hs,hk⟩; omega
    · intro h
      exact ⟨k-s,0,k-(k-s),0,by omega,by omega,by omega⟩
  split
  · constructor
    · rintro ⟨a,b,u,v,hr,hs,hk⟩; omega
    · intro h
      exact ⟨0,k-r/2,0,r/2,by omega,by omega,by omega⟩
  set z := (r-2*k)/6
  constructor
  · rintro ⟨a,b,u,v,hr,hs,hk⟩
    omega
  · rintro (h|⟨h,h',h''⟩)
    · exact ⟨0,0,z,k-z,by omega,by omega,by omega⟩
    · exact ⟨0,1,z+1,k-z-2,by omega,by omega,by omega⟩

def envelope (r s : ℕ) :=
  min ((r+8*s)/16) (min ((5*r+6*s)/46) ((2*r+s)/10))

theorem Pack.upper {r s k : ℕ} (hp : Pack r s k) : k ≤ envelope r s := by
  obtain ⟨a,b,u,v,h,h',h''⟩ := hp
  unfold envelope
  omega

theorem within_one (r s : ℕ) : Pack r s (envelope r s - 1) := by
  rw [packing_test]
  unfold envelope fits
  split
  · omega
  split
  · omega
  left
  omega

def saving (r s : ℕ) : ℕ :=
  let k := envelope r s
  if fits r s k then k else k-1

theorem best (r s : ℕ) :
    Pack r s (saving r s) ∧ ∀ k, Pack r s k → k ≤ saving r s := by
  simp only [saving]
  split
  · exact ⟨(packing_test ..).mpr (by assumption),fun _ hp => hp.upper⟩
  · refine ⟨within_one ..,fun k hp => ?_⟩
    have hu := hp.upper
    by_cases he : k=envelope r s
    · subst k
      have := (packing_test ..).mp hp
      contradiction
    · omega

end Twos
