import Example

namespace FibTrees
noncomputable section
open scoped goldenRatio
open Real
variable {p q x y z : Point} {d : Bool}

theorem ray_path (n : ℕ) : Path B (leftRay B n) := by
  induction n with
  | zero => exact .root _
  | succ n h => exact .more false h

theorem candidate_upper (n : ℕ) : Common A B (candidate n) := by
  constructor
  · rw [address_A,candidate_code,sub_prefix]
    exact ⟨[true,true] ++ trail n,rfl⟩
  · rw [correspondence]
    exact .more true (ray_path _)

theorem division (p : Point) (h : Path B p) :
    (∃ n, p=leftRay B n) ∨ ∃ n, Path (entry n) p := by
  generalize e : B = x at h
  induction h with
  | root x => exact .inl ⟨0,rfl⟩
  | @more d x z f ih =>
    subst x
    rcases ih rfl with ⟨n,rfl⟩|⟨n,a⟩
    · cases d
      · exact .inl ⟨n+1,rfl⟩
      · exact .inr ⟨n,.root _⟩
    · exact .inr ⟨n,.more d a⟩

theorem even_out (n : ℕ) : ¬ ∃ p, Common A (entry (2*n+0)) p := by
  rw [address_A,entry_code 0 n (by decide),compare_iff (addr_inside _) (addr_inside _),
    sub_prefix,sub_prefix]
  simp [starts,List.cons_prefix_cons]

theorem candidates (a : Common A B p) : ∃ n, Sub (candidate n) p := by
  obtain ⟨h,k⟩ := a
  rw [correspondence] at k
  rcases division p k with ⟨n,rfl⟩|⟨m,a⟩
  · have x : Inside A := by rw [address_A];exact addr_inside _
    have b := preserved x ((correspondence _ _).mp h)
    exact ((above_ray n).not_ge b.2.le).elim
  · rw [←correspondence] at a
    rcases show m=2*(m/2)+0 ∨ m=2*(m/2)+1 by omega with e|e
    · rw [e] at a
      exact (even_out _ ⟨p,h,a⟩).elim
    · rw [e] at a
      exact ⟨m/2,a⟩

theorem cones_example (p : Point) : Common A B p ↔ ∃! n, Sub (candidate n) p := by
  constructor
  · intro a
    obtain ⟨n,b⟩ := candidates a
    refine ⟨n,b,?_⟩
    intro m c
    have e := (compare_iff (candidate_inside m) (candidate_inside n)).mp ⟨p,c,b⟩
    rw [candidate_compare,candidate_compare] at e
    exact e.elim id Eq.symm
  · rintro ⟨n,t,_⟩
    exact ⟨sub_trans (candidate_upper n).1 t,sub_trans (candidate_upper n).2 t⟩

theorem minimal_candidate (n : ℕ) : Minimal A B (candidate n) := by
  refine ⟨candidate_upper n,?_⟩
  intro p a b
  obtain ⟨m,t⟩ := candidates a
  obtain rfl := candidate_compare.mp (sub_trans t b)
  exact sub_anti b t

theorem exactly : {p | Minimal A B p} = Set.range candidate := by
  ext p
  constructor
  · intro a
    obtain ⟨f,g⟩ := (show Minimal A B p from a)
    obtain ⟨n,t⟩ := candidates f
    exact ⟨n,g _ (candidate_upper n) t⟩
  · rintro ⟨n,rfl⟩
    exact minimal_candidate n

theorem infinitely_many : Set.Infinite {p | Minimal A B p} := by
  rw [exactly]
  exact Set.infinite_range_of_injective (fun _ _ e => candidate_compare.mp (by rw [e];exact sub_refl _))

theorem printed_minima : Minimal A B C ∧ Minimal A B D ∧ ¬Sub C D ∧ ¬Sub D C := by
  change Minimal A B (candidate 0) ∧ Minimal A B (candidate 1) ∧
    ¬Sub (candidate 0) (candidate 1) ∧ ¬Sub (candidate 1) (candidate 0)
  rw [candidate_compare,candidate_compare]
  exact ⟨minimal_candidate _,minimal_candidate _,by decide,by decide⟩

theorem printed_failure : ¬ ∃ p, Least A B p := by
  rintro ⟨p,a,b⟩
  obtain ⟨c,d,e,_⟩ := printed_minima
  have t := c.2 p a (b _ c.1)
  exact e (t ▸ b _ d.1)

theorem conditional_failure : ¬ (∀ x y : Point, (∃ p, Common x y p) → ∃ p, Least x y p) :=
  fun h => printed_failure (h A B ⟨C,printed_minima.1.1⟩)

end
end FibTrees
