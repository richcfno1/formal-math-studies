import Decision

/-!
A transfer identity valid even between unequal records and state dimensions.
The entries in the trace are signed scalar differences in the measured blocks.
-/
noncomputable section
open LinearMap Submodule Module

namespace Response
variable {A P Q X : Type}
  [AddCommGroup P] [Module ℝ P] [AddCommGroup Q] [Module ℝ Q]
  [AddCommGroup X] [Module ℝ X]

variable {Y : Type} [AddCommGroup Y] [Module ℝ Y]
variable (M : Model A P Q X) (N : Model A P Q Y)

def directError (p : P) (q : Q →ₗ[ℝ] ℝ) :=
  q ((observe N).H p) - q ((observe M).H p)

def shiftError (a : A) (p : P) (q : Q →ₗ[ℝ] ℝ) :=
  q ((observe M).G a p) - q ((observe N).G a p)

def inError (q : Q →ₗ[ℝ] ℝ) := q (observe M).r - q (observe N).r

def outError (p : P) := (observe M).l p - (observe N).l p

/-- A forward sequence of input probes and a backward sequence of output probes.
The most recent defect is at the front of the list. -/
inductive Trace : List A → P → (Q →ₗ[ℝ] ℝ) → List ℝ → Prop where
  | start (p : P) (q : Q →ₗ[ℝ] ℝ) (hp : M.J p = M.x) :
    Trace [] p q [directError M N p q, inError M N q]
  | step {w : List A} {p : P} {q : Q →ₗ[ℝ] ℝ} {d : List ℝ}
      (t : Trace w p q d) (a : A) (p' : P) (q' : Q →ₗ[ℝ] ℝ)
      (hp : M.J p' = M.T a (M.J p)) (hq : q ∘ₗ N.K = q' ∘ₗ (N.K ∘ₗ N.T a)) :
    Trace (a::w) p' q' (directError M N p' q' :: shiftError M N a p q' :: d)

def defects (w : List A) (d : List ℝ) : Prop :=
  ∃ p q b, Trace M N w p q b ∧ q ∘ₗ N.K = N.y ∧ d = outError M N p :: b

theorem trace_sum {w : List A} {p : P} {q : Q →ₗ[ℝ] ℝ} {d : List ℝ}
    (t : Trace M N w p q d) :
    M.J p = run M w M.x ∧ d.length = 2*w.length+2 ∧
    d.sum = q (N.K (N.J p)) - q (N.K (run N w N.x)) := by
  induction t with
  | start p q hp =>
    refine ⟨hp, rfl, ?_⟩
    simp only [List.sum_cons, List.sum_nil, directError, inError, observe, comp_apply,
      hp, run, id_apply]
    ring
  | @step w p q d t a p' q' hp hq ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    refine ⟨by rw [hp, h₁]; rfl, by simp only [List.length_cons]; omega, ?_⟩
    have h (u : Y) : q (N.K u) = q' (N.K (N.T a u)) := LinearMap.congr_fun hq u
    simp only [List.sum_cons, directError, shiftError, observe, comp_apply, h₃, run, hp, h]
    ring

theorem transfer {w : List A} {d : List ℝ} (hd : defects M N w d) :
    d.length = 2*w.length+3 ∧ d.sum = answer M w - answer N w := by
  obtain ⟨p, q, b, t, hq, rfl⟩ := hd
  obtain ⟨h₁, h₂, h₃⟩ := trace_sum M N t
  refine ⟨by rw [List.length_cons, h₂], ?_⟩
  have h (u : Y) : q (N.K u) = N.y u := LinearMap.congr_fun hq u
  simp only [List.sum_cons, outError, observe, comp_apply, h₁, h₃, h, answer]
  ring

theorem factor (f : Y →ₗ[ℝ] ℝ) (hf : ker N.K ≤ ker f) :
    ∃ q : Q →ₗ[ℝ] ℝ, q ∘ₗ N.K = f := by
  obtain ⟨s, hs⟩ := exists_rightInverse_of_surjective N.K.rangeRestrict
    (range_eq_top.mpr (by rintro ⟨_, w, rfl⟩; exact ⟨w, rfl⟩))
  obtain ⟨p, hp⟩ := exists_leftInverse_of_injective (range N.K).subtype
    (ker_eq_bot.mpr (Submodule.injective_subtype _))
  refine ⟨f ∘ₗ (s ∘ₗ p), ?_⟩
  ext v
  have h : p (N.K v) = N.K.rangeRestrict v := LinearMap.congr_fun hp (N.K.rangeRestrict v)
  have h' : N.K (s (p (N.K v))) = N.K v := by
    rw [h]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (N.K.rangeRestrict v))
  change f (s (p (N.K v))) = f v
  rw [← sub_eq_zero, ← map_sub]
  exact mem_ker.mp (hf (mem_ker.mpr (by rw [map_sub, h', sub_self])))

theorem exists_trace (w : List A) (q : Q →ₗ[ℝ] ℝ)
    (hm : possible M w.length ≤ range M.J)
    (hn : errorSpace N w.length ≤ ker (q ∘ₗ N.K)) :
    ∃ p d, Trace M N w p q d := by
  induction w generalizing q with
  | nil =>
    obtain ⟨p, hp⟩ := hm (show M.x ∈ possible M 0 from
      (span_singleton_le_iff_mem _ _).mp le_sup_right)
    exact ⟨p, _, Trace.start p q hp⟩
  | cons a w ih =>
    have he : errorSpace N w.length ≤ ker (q ∘ₗ (N.K ∘ₗ N.T a)) :=
      fun _ hx => hn (grow_step N _ a w.length hx)
    obtain ⟨t, ht⟩ := factor N _ ((tower_mono N (ker N.K) (Nat.zero_le _)).trans he)
    obtain ⟨p, d, hd⟩ := ih t ((tower_mono M _ (Nat.le_succ _)).trans hm)
      (by rw [ht]; exact he)
    have h := (trace_sum M N hd).1
    have hx : M.J p ∈ possible M w.length := by
      rw [h]
      exact tower_run M _ le_rfl ((span_singleton_le_iff_mem _ _).mp le_sup_right)
    obtain ⟨p', hp⟩ := hm (grow_step M _ a _ hx)
    exact ⟨p', _, Trace.step hd a p' q hp ht⟩

theorem has_defects (w : List A) (hm : possible M w.length ≤ range M.J)
    (hn : errorSpace N w.length ≤ ker N.y) :
    ∃ d, defects M N w d := by
  obtain ⟨q, hq⟩ := factor N _ ((tower_mono N (ker N.K) (Nat.zero_le _)).trans hn)
  obtain ⟨p, b, t⟩ := exists_trace M N w q hm (by rw [hq]; exact hn)
  exact ⟨_, p, q, b, t, hq, rfl⟩

theorem list_bound (b : List ℝ) (ε : ℝ) (h : ∀ t ∈ b, |t| ≤ ε) :
    |b.sum| ≤ (b.length : ℝ) * ε := by
  induction b with
  | nil => simp
  | cons x b ih =>
    specialize ih (fun t ht => h t (List.mem_cons_of_mem x ht))
    have hx := h x (List.mem_cons_self)
    rw [List.sum_cons, List.length_cons, Nat.cast_succ]
    exact (abs_add_le x _).trans (by linarith)

theorem stability {w : List A} {d : List ℝ} (hd : defects M N w d)
    (ε : ℝ) (h : ∀ t ∈ d, |t| ≤ ε) :
    |answer M w - answer N w| ≤ (2 * (w.length : ℝ) + 3) * ε := by
  obtain ⟨hl, he⟩ := transfer M N hd
  have hh := list_bound d ε h
  rw [he, hl] at hh
  push_cast at hh
  exact hh

end Response
