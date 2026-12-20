import Candidates
import Charge
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
namespace Powers
variable {n k : ℕ} {β : Cut} {w : Word n}

open scoped Classical

noncomputable def failed (β : Cut) (w : Word n) :=
  (extensions w).filter (Bad β)

noncomputable def good (β : Cut) (w : Word n) :=
  (extensions w).filter (Free β)

theorem good_spec {z : Word n} :
    z∈good β w ↔ (∃ g, Insertion w z g) ∧ Free β z := by
  rw [good,Finset.mem_filter,extensions_spec]

theorem partition (β : Cut) (w : Word n) :
    (good β w).card+(failed β w).card=(extensions w).card := by
  have same : good β w=extensions w \ failed β w := by
    ext z
    simp [good,failed,Free]
    tauto
  rw [same]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)

theorem failed_bound (v : Free β w) (e : Room β k) :
    (failed β w).card*k≤w.length := by
  have exists_f (z : Word n) : ∃ f : Fin k → ℕ, z∈failed β w →
      Function.Injective f ∧ ∀ i, 0<f i ∧ f i≤w.length ∧ Charge β w z (f i) := by
    by_cases h : z∈failed β w
    · obtain ⟨u,b⟩ := Finset.mem_filter.mp h
      obtain ⟨g,d⟩ := extensions_spec.mp u
      obtain ⟨f,c⟩ := charges d b e
      exact ⟨f,fun _ => c⟩
    · exact ⟨fun _ => 0,fun t => False.elim (h t)⟩
  let F (z : Word n) (i : Fin k) := (exists_f z).choose i
  have prop (z : Word n) (h : z∈failed β w) :
      Function.Injective (F z) ∧ ∀ i, 0<F z i ∧ F z i≤w.length ∧ Charge β w z (F z i) :=
    (exists_f z).choose_spec h
  let T := (failed β w) ×ˢ (Finset.univ : Finset (Fin k))
  let G : Word n × Fin k → ℕ := fun s => F s.1 s.2 - 1
  have m : Set.MapsTo G T (Finset.range w.length) := by
    rintro ⟨z,i⟩ h
    have a := (prop z (Finset.mem_product.mp h).1).2 i
    apply Finset.mem_range.mpr
    change F z i - 1 < w.length
    omega
  have j : Set.InjOn G T := by
    rintro ⟨z,i⟩ h ⟨y,t⟩ r l
    have d := prop z (Finset.mem_product.mp h).1
    have a := d.2 i
    have b := (prop y (Finset.mem_product.mp r).1).2 t
    change F z i-1=F y t-1 at l
    have g : F z i = F y t := by omega
    have q : z=y := Charge.unique v a.2.2 (g.symm ▸ b.2.2)
    subst y
    rw [d.1 g]
  have bound := Finset.card_le_card_of_injOn G m j
  simpa [T] using bound

theorem good_bound (v : Free β w) (e : Room β k) (h : 0<k) :
    (w.length+1)*n-w.length-w.length/k≤(good β w).card := by
  have f := (Nat.le_div_iff_mul_le h).mpr (failed_bound v e)
  have g := extension_count w
  have t := partition β w
  omega
end Powers
