import Stability
import Rounding

/-! Attainment on an arbitrary finite vertex type. Each witness has a
universal vertex on each side, even when deleting one cross-edge. -/
namespace Irregularity
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]

def Family (G : Graph V) (k : ℤ) : Prop :=
  Connected G ∧ Free G ∧ (k=1 → ¬ CompleteBipartite G)

def Model (G : Graph V) (k a : ℤ) : Prop :=
  ∃ A B, Sides G A B ∧ count A = a ∧ count (holes G A B) = k

variable {G : Graph V} {A B : Finset V} {k a : ℤ}

def build (p : Parts A B) (F : Finset (V × V)) : Graph V where
  adj x y := (x ∈ A ∧ y ∈ B ∧ (x,y) ∉ F) ∨ (y ∈ A ∧ x ∈ B ∧ (y,x) ∉ F)
  symm := fun e => e.symm
  loop x := by
    rintro (⟨u,v,_⟩|⟨u,v,_⟩) <;> exact disjoint_left.mp p.disj u v

theorem build_sides (p : Parts A B) (F : Finset (V × V)) :
    Sides (build p F) A B := by
  refine ⟨p,?_,?_⟩
  · rintro x y u v (⟨_,b,_⟩|⟨_,b,_⟩)
    · exact disjoint_left.mp p.disj v b
    · exact disjoint_left.mp p.disj u b
  · rintro x y u v (⟨a,_,_⟩|⟨a,_,_⟩)
    · exact disjoint_left.mp p.disj a u
    · exact disjoint_left.mp p.disj a v

theorem build_holes (p : Parts A B) {F : Finset (V × V)} (f : F ⊆ A ×ˢ B) :
    holes (build p F) A B = F := by
  ext e
  rw [mem_hole]
  constructor
  · rintro ⟨⟨u,v⟩,b⟩
    by_contra q
    exact b (Or.inl ⟨u,v,q⟩)
  intro he
  obtain ⟨u,v⟩ := mem_product.mp (f he)
  refine ⟨⟨u,v⟩,?_⟩
  rintro (⟨_,_,ne⟩|⟨a,_,_⟩)
  · exact ne he
  · exact disjoint_left.mp p.disj a v

theorem anchors (p : Parts A B) {u v : V} (_hu : u ∈ A) (hv : v ∈ B)
    (left : ∀ x ∈ A, G.adj x v) (right : ∀ y ∈ B, G.adj u y) : Connected G := by
  rintro T ⟨x,hx⟩ ⟨y,hy⟩
  by_contra b
  have same {a b : V} (e : G.adj a b) : a ∈ T ↔ b ∈ T := by
    constructor
    · intro w
      by_contra z
      exact ‹¬ ∃ i ∈ T, ∃ j ∉ T, G.adj i j› ⟨a,w,b,z,e⟩
    · intro w
      by_contra z
      exact ‹¬ ∃ i ∈ T, ∃ j ∉ T, G.adj i j› ⟨b,w,a,z,G.symm e⟩
  have each (z : V) : z ∈ T ↔ v ∈ T := by
    rcases p.mem z with a|c
    · exact same (left _ a)
    · exact (same (right _ c)).symm.trans (same (right _ hv))
  exact hy ((each y).mpr ((each x).mp hx))

theorem parts_of_size (v : Admissible (n V) k a) (s : Scope (n V) k) :
    ∃ A B : Finset V, Parts A B ∧ count A = a ∧ count B = n V - a := by
  unfold Admissible n at v
  unfold Scope n at s
  obtain ⟨A,ha⟩ := powersetCard_nonempty.mpr (show a.toNat ≤ #(univ : Finset V) by
    rw [card_univ]; omega)
  have t := (mem_powersetCard.mp ha).2
  have p : Parts A Aᶜ := ⟨disjoint_compl_right, by simp⟩
  have c : count A = a := by unfold count; omega
  exact ⟨A,Aᶜ,p,c,by linarith [p.total]⟩

theorem realize (s : Scope (n V) k) (v : Admissible (n V) k a) :
    ∃ H : Graph V, Family H k ∧ Model H k a := by
  obtain ⟨A,B,p,pa,pb⟩ := parts_of_size v s
  have aa : k+1 ≤ (A.card:ℤ) := show k+1 ≤ count A by rw [pa]; exact v.1
  have bb : k+1 ≤ (B.card:ℤ) := show k+1 ≤ count B by rw [pb]; exact v.2
  have k0 : 0 ≤ k := by unfold Scope at s; omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #A by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #B by omega)
  rcases s with ⟨rfl,_⟩|⟨rfl,r⟩
  · have t := build_sides p ∅
    have c : Connected (build p ∅) :=
      anchors p hx hy (fun _ h => Or.inl ⟨h,hy,notMem_empty _⟩)
        (fun _ h => Or.inl ⟨hx,h,notMem_empty _⟩)
    refine ⟨_,⟨c,t.free,by simp⟩,A,B,t,pa,?_⟩
    rw [build_holes p (empty_subset _)]; simp [count]
  · obtain ⟨u,hu,ne⟩ := exists_mem_ne (show 1 < #A by omega) x
    obtain ⟨v,hv,nv⟩ := exists_mem_ne (show 1 < #B by omega) y
    have t := build_sides p {(x,y)}
    have c : Connected (build p {(x,y)}) :=
      anchors p hu hv (fun _ h => Or.inl ⟨h,hv,by simp [nv]⟩)
        (fun _ h => Or.inl ⟨hu,h,by simp [ne]⟩)
    have k : count (holes (build p {(x,y)}) A B) = 1 := by
      rw [build_holes p (singleton_subset_iff.mpr (mem_product.mpr ⟨hx,hy⟩))]
      simp [count]
    refine ⟨_,⟨c,t.free,fun _ b => ?_⟩,A,B,t,pa,k⟩
    linarith [b.zero,t.one k]

theorem Model.admissible (t : Model G k a) (s : Scope (n V) k) (c : Connected G) :
    Admissible (n V) k a := by
  obtain ⟨A,B,p,rfl,rfl⟩ := t
  unfold Scope at s
  have hn : 2 ≤ n V := by omega
  have l := p.room c hn
  have r := p.flip.room c hn
  have m := p.mirror
  have z := p.total
  unfold Admissible; omega

theorem Model.value (t : Model G k a) (s : Scope (n V) k) :
    (n V)^4 - 8*twiceSigma G = loss (n V) k a := by
  obtain ⟨A,B,p,rfl,b⟩ := t
  have eq : deficit G = 2*k*(n V-2) := by
    rcases s with ⟨rfl,_⟩|⟨rfl,_⟩
    · rw [p.zero b]; ring
    · rw [p.one b]; ring
  have r : count B = n V-count A := by linarith [p.total]
  rw [gap,p.total_mass,eq,b,r]
  unfold loss residual; ring

end
end Irregularity
