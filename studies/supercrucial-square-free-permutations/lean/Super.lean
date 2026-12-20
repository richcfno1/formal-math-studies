import Super.Ends
import Super.Glue

namespace Super

theorem construction {m : Nat} {v : Seq} (h : Perm v ((m+1)/4))
    (g : Free v ((m+1)/4)) (hm : 45≤m) (mod : m%8=5) :
    SCrucial (join m v) (m+32) := by
  have f := join_free h g hm mod
  refine ⟨f,?_⟩
  intro r hr q e
  by_cases l : r≤2
  · exact (join_profile h).blocks e l
  by_cases u : m+32-r≤2
  · obtain ⟨K,hq⟩ := bounded q (m+32+1)
    have rev := e.rev hr (join_bound h) hq
    exact fun free => (join_mirror h mod).blocks rev u (free.rev hq)
  exact interior (f.zig (join_inj h)) e (by omega) (by omega)

theorem family (n : Nat) (hn : 77≤n) (mod : n%8=5) :
    ∃ w, Perm w n ∧ SCrucial w n := by
  let m := n-32
  have en : m+32=n := by unfold m; omega
  have hm : 45≤m := by omega
  have eq : m%8=5 := by omega
  obtain ⟨v,h,g⟩ := supply ((m+1)/4)
  rw [← en]
  exact ⟨_,norm_perm (join_inj h), (norm_same _ _).crucial (construction h g hm eq)⟩

/-- Journal of Integer Sequences 18 (2015), Article 15.6.5, Conjecture 10. -/
theorem journal : Journal := by
  intro N
  exact ⟨8*N+77,by omega,family _ (by omega) (by omega)⟩

/-- Expanded statement with deletion of a single position in the extended permutation. -/
theorem all_insertions (N : Nat) :
    ∃ n, N < n ∧ ∃ w, Perm w n ∧ Free w n ∧
      ∀ r, r≤n → ∀ q, Perm q (n+1) →
        (∀ i j, i<n → j<n → (w i < w j ↔ q (shift r i) < q (shift r j))) →
        ∃ s p, 2≤p ∧ s+2*p≤n+1 ∧
          ∀ a b, a<p → b<p → (q (s+a) < q (s+b) ↔ q (s+p+a) < q (s+p+b)) := by
  obtain ⟨n,hn,w,h,f,cr⟩ := journal N
  refine ⟨n,hn,w,h,f,?_⟩
  intro r hr q d pat
  have ext : Extension w q n r := by
    refine ⟨d.1,?_⟩
    intro i j hi hj
    apply Bool.eq_iff_iff.mpr
    rw [cmp,cmp,decide_eq_true_eq,decide_eq_true_eq]
    exact pat _ _ hi hj
  apply Classical.byContradiction
  intro no
  apply cr _ hr q ext
  intro s p hp hl sq
  apply no
  refine ⟨s,p,hp,hl,?_⟩
  intro a b ha hb
  have e := Bool.eq_iff_iff.mp (sq a b ha hb)
  rwa [cmp,cmp,decide_eq_true_eq,decide_eq_true_eq] at e

end Super
