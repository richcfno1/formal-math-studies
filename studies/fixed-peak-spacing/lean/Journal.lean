import Gaps
import Valley
import Uniform
namespace Peak
noncomputable section

def maximal (n s : ℕ) (p : List Bool) : Prop :=
  p.length=n ∧ p.count true=s ∧
    ∀ q : List Bool, q.length=n → q.count true=s → count n q ≤ count n p

def equidistribution (n s : ℕ) : Prop := ∀ p, maximal n s p → turan (gaps p)

variable {n s : ℕ} {D : List ℕ} {p : List Bool}

theorem formula (h : profile D) (e : D.sum=n+1) :
    (count n (marks D) : ℝ) = (n.factorial : ℝ) * chain D 1 1 := by
  have := profile_sum_ge_two h
  have v := valleys D h
  rw [e,Nat.add_sub_cancel] at v
  rw [uniform n (by omega),v]

theorem realizable (h : profile D) (e : D.sum=n+1) : 0 < count n (marks D) := by
  have t : 0 < (count n (marks D) : ℝ) := by
    rw [formula h e]
    exact mul_pos (by positivity) (chain_pos h.2 zero_lt_one zero_lt_one)
  exact_mod_cast t

theorem positive_max (h : 2*s+1 ≤ n) (m : maximal n s p) : 0 < count n p := by
  obtain ⟨D,w,l,e⟩ := profile_exists h
  have k := marks_count w
  exact (realizable w e).trans_le (m.2.2 _ (by rw [marks_length w,e];omega) (by omega))

theorem peakTransfer (h : profile D) (e : D.sum=n+1) (t : ¬turan D) :
    ∃ E, profile E ∧ E.length = D.length ∧ E.sum = n+1 ∧
      count n (marks D) < count n (marks E) := by
  obtain ⟨E,w,l,z,q⟩ := improvement h t
  refine ⟨E,w,l,z.trans e,?_⟩
  have u : (count n (marks D) : ℝ) < count n (marks E) := by
    rw [formula h e,formula w (z.trans e)]
    exact mul_lt_mul_of_pos_left q (by positivity)
  exact_mod_cast u

theorem conjecture19a (h : 2*s+1 ≤ n) : equidistribution n s := by
  intro p m
  obtain ⟨D,w,rfl,e,l⟩ := count_profile (by omega) m.1 (positive_max h m)
  rw [gaps_marks w]
  by_contra t
  obtain ⟨E,k,j,z,q⟩ := peakTransfer w e t
  have c := marks_count k
  have b := m.2.1
  exact q.not_ge (m.2.2 _ (by rw [marks_length k,z];omega) (by omega))

theorem initialSize (h : s ≤ n) :
    (List.replicate s true ++ List.replicate (n-s) false).length=n ∧
    (List.replicate s true ++ List.replicate (n-s) false).count true=s := by
  simp [List.count_replicate]; omega

theorem maximumExists (h : s ≤ n) : ∃ p, maximal n s p := by
  classical
  let A := Finset.univ.filter fun f : Fin n → Bool => (List.ofFn f).count true=s
  have incl (p : List Bool) (l : p.length=n) (k : p.count true=s) :
      ∃ f ∈ A, List.ofFn f = p := by
    subst n
    exact ⟨p.get,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [List.ofFn_get];exact k⟩,List.ofFn_get _⟩
  obtain ⟨l,k⟩ := initialSize h
  obtain ⟨f,u,_⟩ := incl _ l k
  obtain ⟨g,v,r⟩ := A.exists_max_image (fun f => count n (List.ofFn f)) ⟨f,u⟩
  refine ⟨List.ofFn g,by simp,(Finset.mem_filter.mp v).2,?_⟩
  intro q b c
  obtain ⟨j,e,rfl⟩ := incl _ b c
  exact r j e

theorem allParameters (hn : 0 < n) (hs : 0 < s) :
    equidistribution n s ↔ 2*s+1 ≤ n ∨ n ≤ s+1 := by
  constructor
  · intro u
    by_contra! w
    have h := initialSize (show s ≤ n by omega)
    have v := u _ ⟨h.1,h.2,fun q l k => by rw [zeros hn w.1 l k];omega⟩
    rw [initialOnes] at v
    have c := v (n-s+1) (by simp) 1 (by simp [List.mem_replicate,hs.ne'])
    omega
  rintro (v|v)
  · exact conjecture19a v
  intro p m
  exact dense (by rw [m.1,m.2.1];exact v)

theorem literalException : ¬equidistribution 5 3 := by
  rw [allParameters (by decide) (by decide)]
  decide

end
end Peak
