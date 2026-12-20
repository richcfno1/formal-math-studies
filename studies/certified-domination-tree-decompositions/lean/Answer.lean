import Upper
import Character

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Certified
variable {V : Type} [Fintype V] {G H : SimpleGraph V}
set_option linter.unusedSectionVars false
open Node
variable {t r : ℕ}

/-- Even outside minimality, the allowed components have a local property.
A neighbour of a leaf is either a star centre or an inserted bivalent vertex. -/
def supportRule (G : SimpleGraph V) : Prop :=
  ∀ x y, leaf G y x → star G x ∨ ∃ z, middle G x y z

theorem ruled {D : Finset V} (h : template G D) : supportRule G := by
  intro x y l
  have hx := leaf_support l (pairing_cert h.1)
  by_cases all : ∀ z, G.Adj x z → leaf G z x
  · obtain ⟨a,b,n,e,f,_⟩ := h.1.2 _ hx
    exact Or.inl ⟨⟨a,b,n,e,f⟩,all⟩
  push Not at all
  obtain ⟨z,a,n⟩ := all
  obtain ⟨w,m⟩ := h.2.2.1 _ hx _ a n
  rcases m.2.2.2 _ l.1.symm with rfl|rfl
  · exact Or.inr ⟨_,m⟩
  exact Or.inr ⟨_,m.1.symm,m.2.2.1,m.2.1,fun _ f => (m.2.2.2 _ f).symm⟩

theorem any_decomposition (ht : 1 ≤ t) (K : SimpleGraph (Node t r))
    (sub : K ≤ family t r) (d : dd2 K) (sr : supportRule K) :
    K = forest t r := by
  obtain ⟨D,h⟩ := d
  have f := (forced ht sub h).1
  have no (i : Fin r) : ¬ K.Adj (s i) (b i) := by
    intro a
    have u0 := leaf_lifts sub h (atU i)
    have v0 := leaf_lifts sub h (atV i)
    rcases sr _ _ u0 with st|⟨w,m⟩
    · have L := st.2 _ a
      have e : K.Adj (b i) (Node.a i) := f (Or.inl ⟨⟨by simp,rfl⟩,trivial⟩)
      have := L.2 _ e
      contradiction
    · have bw := (m.2.2.2 _ a).resolve_left (by simp)
      have vw := (m.2.2.2 _ v0.1.symm).resolve_left (by simp)
      exact absurd (bw.trans vw.symm) (by simp)
  have keep {x y : Node t r} (a : K.Adj x y) (c : child x y) : retained x := by
    rcases c with ⟨_,rfl⟩
    cases x with
    | s i => exact (no i a).elim
    | _ => trivial
  refine le_antisymm ?_ f
  intro x y a
  exact (sub a).imp (fun c => ⟨c,keep a c⟩) (fun c => ⟨c,keep a.symm c⟩)

theorem exact_gap (ht : 1 ≤ t) (hr : 2 ≤ r) :
    gammaCer (family t r) = gamma (family t r) + min t (r-1) := by
  rw [dom_exact t (by omega),cert_exact ht hr]
  omega

theorem refuted (ht : 1 ≤ t) (hr : 2 ≤ r) :
    (family t r).IsTree ∧
    (∃! K, decomposition (family t r) K) ∧
    (∀ K, decomposition (family t r) K → good K) ∧
    gamma (family t r) < gammaCer (family t r) ∧
    ¬ conjecture (family t r) ∧ ¬ allReadings (family t r) := by
  have df := (unique_decomposition ht (forest t r)).mpr rfl
  have gf := template_shape (components ht r)
  have all : ∀ K, decomposition (family t r) K → good K :=
    fun K d => (unique_decomposition ht K).mp d |>.symm ▸ gf
  have lt : gamma (family t r) < gammaCer (family t r) := by
    rw [exact_gap ht hr]
    omega
  exact ⟨tree t r, ⟨_,df,fun K => (unique_decomposition ht K).mp⟩,all,lt,
    fun eq => lt.ne (eq.mpr ⟨_,df,gf⟩),fun eq => lt.ne (eq.mpr ⟨⟨_,df⟩,all⟩)⟩

theorem arbitrary_gap (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (Node k (k+1)) = 7*k + 6 ∧
    (family k (k+1)).IsTree ∧
    ¬ conjecture (family k (k+1)) ∧
    gammaCer (family k (k+1)) = gamma (family k (k+1)) + k := by
  have a := refuted hk (r := k+1) (by omega)
  exact ⟨by rw [order]; omega, a.1,a.2.2.2.2.1,by rw [exact_gap hk (by omega)]; omega⟩

end Certified
