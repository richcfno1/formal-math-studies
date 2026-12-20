import Reports

namespace Detect
namespace Graph

variable {V : Type} (G : Graph V)

def Walk : ℕ → V → V → Prop
  | 0,x,y => x=y
  | n+1,x,y => ∃ z ∈ G.N x, Walk n z y

def DiameterLE (k : ℕ) := ∀ x y, ∃ n ≤ k, G.Walk n x y
def Close (side : V → Bool) := ∀ x y, side x = side y → G.Four x y

variable {G} {x y : V} {side : V → Bool}

theorem Four.walk (a : G.Four x y) : G.Walk 4 x y := by
  obtain ⟨i,z,j,a,b,c,d⟩ := a
  exact ⟨i,G.reverse a,z,b,j,G.reverse c,y,d,rfl⟩

theorem two_steps (p : G.Bip side) {a : V} (h : x ∈ G.N a) (k : y ∈ G.N a) :
    side x=side y := by
  have := p h
  have := p k
  cases e : side a <;> cases f : side x <;> cases g : side y <;> grind

theorem Four.same (p : G.Bip side) (a : G.Four x y) : side x=side y := by
  obtain ⟨_,_,_,m,n,r,s⟩ := a
  exact (two_steps p m n).trans (two_steps p r s)

theorem short (c : G.Cubic) (p : G.Bip side) {n : ℕ} (hn : n ≤ 5)
    (a : G.Walk n x y) (eq : side x=side y) : G.Four x y := by
  obtain _|n := n
  · change x=y at a
    subst y
    obtain ⟨z,hz⟩ := c.neighbor x
    exact .short (G.reverse hz) (G.reverse hz)
  obtain ⟨u,xu,a⟩ := a
  obtain _|n := n
  · change u=y at a
    subst y
    exact (p xu eq.symm).elim
  obtain ⟨v,uv,a⟩ := a
  have xv := two_steps p (G.reverse xu) uv
  obtain _|n := n
  · change v=y at a
    subst y
    exact .short (G.reverse xu) uv
  obtain ⟨w,vw,a⟩ := a
  obtain _|n := n
  · change w=y at a
    subst y
    exact (p vw (eq.symm.trans xv)).elim
  obtain ⟨z,wz,a⟩ := a
  obtain _|n := n
  · change z=y at a
    subst y
    exact ⟨u,v,w,G.reverse xu,uv,G.reverse vw,wz⟩
  have vz := two_steps p (G.reverse vw) wz
  have e : n=0 := by omega
  subst n
  obtain ⟨r,zr,t⟩ := a
  change r=y at t
  subst y
  exact (p zr (eq.symm.trans (xv.trans vz))).elim

theorem diameter (c : G.Cubic) (p : G.Bip side) : G.DiameterLE 5 ↔ G.Close side := by
  constructor
  · intro d x y k
    obtain ⟨n,e,w⟩ := d x y
    exact short c p e w k
  · intro h x y
    by_cases eq : side x=side y
    · exact ⟨4,by decide,(h x y eq).walk⟩
    obtain ⟨u,e⟩ := c.neighbor x
    have q : side u = side y := by
      have := p e
      cases a : side u <;> cases b : side x <;> cases f : side y <;> grind
    exact ⟨5,le_rfl,u,e,(h u y q).walk⟩

end Graph
end Detect
