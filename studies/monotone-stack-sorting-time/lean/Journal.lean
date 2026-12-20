import Machine

open List
namespace MonoStack

def identity (n : ℕ) : Word := (range n).map (fun j : ℕ => (j:ℤ)+1)
def Sn (n : ℕ) (p : Word) := p ~ identity n

def FirstHit (f : Word → Word) (n : ℕ) (p : Word) (k : ℕ) :=
  f^[k] p = identity n ∧ ∀ j < k, f^[j] p ≠ identity n

def times (f : Word → Word) (n : ℕ) :=
  {k : ℕ | ∃ p, Sn n p ∧ FirstHit f n p k}

theorem identity_asc (n : ℕ) : Asc (identity n) := by
  simp only [Asc,identity,pairwise_map]
  exact (pairwise_lt_range (n:=n)).imp (by intro i j lt; change i < j at lt; omega)

@[simp] theorem identity_length (n : ℕ) : (identity n).length = n := by simp [identity]

theorem id_of_asc {n : ℕ} {p : Word} (sp : Sn n p) (a : Asc p) :
    p = identity n :=
  Perm.eq_of_pairwise (by intros; omega) a (identity_asc n) sp

theorem sn_length {n : ℕ} {p : Word} (sp : Sn n p) : p.length = n :=
  sp.length_eq.trans (identity_length n)

theorem sn_nodup {n : ℕ} {p : Word} (sp : Sn n p) : p.Nodup :=
  sp.nodup_iff.mpr (identity_asc _).nodup

theorem at_next {f : Word → Word} (hf : StackRule f) {p : Word} {n k : ℕ}
    (sp : Sn n p) (h : Desc (pass p k)) :
    f^[k+1] p = identity n := by
  rw [iterate_pass hf (sn_nodup sp),pass_succ,t_mono (.inr h)]
  exact id_of_asc ((reverse_perm _).trans ((pass_perm _ _).trans sp)) (pairwise_reverse.mpr h)

theorem total_bound {f : Word → Word} (hf : StackRule f) {n : ℕ} (hn : 3 ≤ n)
    {p : Word} (sp : Sn n p) :
    ∃ k, k ≤ limit n ∧ FirstHit f n p k := by
  have l := sn_length sp
  have d := sn_nodup sp
  obtain ⟨k,⟨h,he⟩,lb⟩ := upper_mono d (by omega)
  rw [l] at lb
  have early (j : ℕ) (hj : j < k) : f^[j] p ≠ identity n := by
    rw [iterate_pass hf d]
    intro e
    exact he j hj (.inl (e.symm ▸ identity_asc n))
  by_cases a : Asc (pass p k)
  · refine ⟨k,by omega,?_,early⟩
    rw [iterate_pass hf d]
    exact id_of_asc ((pass_perm _ _).trans sp) a
  · refine ⟨k+1,lb,at_next hf sp (h.resolve_left a),?_⟩
    intro j hj
    by_cases hj' : j = k
    · subst j
      rw [iterate_pass hf d]
      intro e
      exact a (e.symm ▸ identity_asc n)
    exact early j (by omega)

theorem exact_hit {f : Word → Word} (hf : StackRule f) {p : Word} {n k : ℕ}
    (sp : Sn n p) (hn : 3 ≤ n) (h : Slow p k) : FirstHit f n p (k+1) := by
  refine ⟨at_next hf sp h.2,?_⟩
  intro j hj
  rw [iterate_pass hf (sn_nodup sp)]
  intro e
  have a : Asc (pass p j) := e.symm ▸ identity_asc n
  by_cases he : j = k
  · subst j
    have l := (pass_perm p k).length_eq.trans (sn_length sp)
    exact mono_split (by omega) a h.2
  · exact h.1.2 j (by omega) (.inl a)

theorem attained {f : Word → Word} (hf : StackRule f) {n : ℕ} (hn : 3 ≤ n) :
    limit n ∈ times f n := by
  obtain ⟨w,hw,slow⟩ := lower_exists (identity_asc n) (by simpa)
  rw [identity_length] at slow
  have he := exact_hit hf (n:=n) hw hn slow
  rw [show limit n - 1 + 1 = limit n by unfold limit; split <;> omega] at he
  exact ⟨w,hw,he⟩

theorem journal {f : Word → Word} (hf : StackRule f) {n : ℕ} (hn : 3 ≤ n) :
    IsGreatest (times f n) (if n % 2 = 1 then 2*n-3 else 2*n-4) := by
  rw [show (if n % 2 = 1 then 2*n-3 else 2*n-4) = limit n by
    unfold limit; split <;> split <;> omega]
  refine ⟨attained hf hn,?_⟩
  rintro k ⟨p,sp,hit⟩
  obtain ⟨j,le,e⟩ := total_bound hf hn sp
  exact le_trans (le_of_not_gt fun lt => hit.2 _ lt e.1) le

theorem conjecture_4_1 {n : ℕ} (hn : 3 ≤ n) :
    IsGreatest (times t n) (if n % 2 = 1 then 2*n-3 else 2*n-4) := journal t_rule hn

end MonoStack
