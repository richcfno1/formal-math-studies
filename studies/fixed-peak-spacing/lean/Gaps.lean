import Realizable
import Improvement
namespace Peak
noncomputable section

def scan : ℕ → List Bool → List ℕ
  | r, [] => [r]
  | r, false::p => scan (r+1) p
  | r, true::p => r :: scan 1 p

def gaps := scan 1

theorem scan_false (r j : ℕ) (p : List Bool) :
    scan r (List.replicate j false ++ p) = scan (r+j) p := by
  induction j generalizing r with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,scan,ih]
    congr 1;omega

theorem gaps_marks {D : List ℕ} (p : profile D) : gaps (marks D) = D := by
  unfold gaps
  induction D with
  | nil => exact (p.1 rfl).elim
  | cons d t ih =>
    have hd := (profile_cons_iff.mp p).1
    cases t with
    | nil =>
      rw [marks,←List.append_nil (List.replicate _ false),scan_false,scan,show 1+(d-1)=d by omega]
    | cons e t =>
      rw [marks,scan_false,scan,ih (tail_profile p),show 1+(d-1)=d by omega]

theorem scan_data (p : List Bool) (r : ℕ) (hr : 1 ≤ r) :
    (scan r p).sum = p.length+r ∧ (scan r p).length = p.count true+1 ∧
      ∀ d ∈ scan r p, 1 ≤ d := by
  induction p generalizing r with
  | nil => simp [scan,hr]
  | cons b p ih =>
    cases b
    · obtain ⟨s,l,k⟩ := ih (r+1) (by omega)
      rw [scan,List.length_cons,List.count_cons]
      exact ⟨by omega,by simpa using l,k⟩
    obtain ⟨s,l,k⟩ := ih 1 le_rfl
    rw [scan,List.length_cons,List.sum_cons,List.length_cons,List.count_cons]
    refine ⟨by omega,by simp [l],?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact hr
    · exact k _ hd

theorem partBound {D : List ℕ} (h : ∀ c ∈ D, 1 ≤ c) :
    D.length ≤ D.sum ∧ ∀ c ∈ D, c + D.length ≤ D.sum+1 := by
  induction D with
  | nil => simp
  | cons d t ih =>
    have a := h d (by simp)
    obtain ⟨l,b⟩ := ih fun c hc => h c (by simp [hc])
    simp only [List.length_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl|k
    · omega
    have := b c k; omega

theorem dense {p : List Bool} (h : p.length ≤ p.count true + 1) : turan (gaps p) := by
  obtain ⟨s,l,k⟩ := scan_data p 1 le_rfl
  intro i hi j hj
  have := (partBound k).2 i hi
  have := k j hj
  omega

theorem sparseBound {D : List ℕ} (h : ∀ d ∈ D, 2 ≤ d) : 2*D.length ≤ D.sum := by
  induction D with
  | nil => simp
  | cons d t ih =>
    have a := h d (by simp)
    have c := ih (fun e he => h e (by simp [he]))
    rw [List.length_cons,List.sum_cons];omega

theorem zeros {n s : ℕ} (hn : 0 < n) (h : n < 2*s+1)
    {p : List Bool} (l : p.length=n) (k : p.count true=s) : count n p=0 := by
  by_contra! r
  obtain ⟨D,t,_,e,f⟩ := count_profile hn l (Nat.pos_of_ne_zero r)
  have := sparseBound t.2
  omega

theorem initialOnes (s m : ℕ) :
    gaps (List.replicate s true ++ List.replicate m false) =
    List.replicate s 1 ++ [m+1] := by
  unfold gaps
  induction s with
  | zero =>
    simp only [List.replicate_zero,List.nil_append]
    rw [←List.append_nil (List.replicate m false),scan_false,scan,Nat.add_comm]
  | succ s ih =>
    rw [List.replicate_succ,List.cons_append,scan,ih,List.replicate_succ,List.cons_append]

end
end Peak
