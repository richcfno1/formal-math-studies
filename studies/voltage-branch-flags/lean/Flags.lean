import Windows
noncomputable section
open scoped Classical
open Submodule Module
namespace Ramification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

inductive Job (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
  | loose (b : Band k V)
  | fixed (z : V)

structure Test (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  job : Job k V
  after : Plane k V → ℕ

def anchor : Job k V → V
  | .loose b => b.pole
  | .fixed z => z

def values [Fintype V] : Job k V → Finset V
  | .loose b => bins b ⊤
  | .fixed z => {z}

def follows (i j : Test k V) : Prop :=
  ∀ b c, i.job = .loose b → j.job = .loose c → b.room ≤ c.room

def aligned (H B : Plane k V) (ts : List (Test k V)) : Prop :=
  ∀ t ∈ ts, ∀ b, t.job = .loose b → H ⊔ b.room = B ⊔ b.room

theorem advance [Fintype V] (H B : Plane k V) (t : Test k V) (ts : List (Test k V))
    (hn : (t :: ts).Pairwise follows) (ha : aligned H B (t :: ts))
    {x : V} (hx : x ∈ values t.job) :
    aligned (adjoin H x) (adjoin B (anchor t.job)) ts := by
  intro u hu b hb
  have e := ha u (by simp [hu]) b hb
  have a : x - anchor t.job ∈ b.room := by
    cases he : t.job with
    | fixed z =>
      rw [he, values, Finset.mem_singleton] at hx
      simp [hx, anchor]
    | loose c =>
      rw [he, values, mem_bins] at hx
      exact ((List.pairwise_cons.mp hn).1 u hu c b he hb) hx.2.1
  rw [adjoin_coset a, adjoin_exchange, e, adjoin_exchange]

/-- Each entry is the span of a prefix of the remaining fixed voltages. -/
def watch : List (Test k V) → List (Plane k V)
  | [] => [⊥]
  | t :: ts => match t.job with
    | .loose _ => watch ts
    | .fixed z => ⊥ :: (watch ts).map (fun L => adjoin L z)

theorem watch_bot (ts : List (Test k V)) : ⊥ ∈ watch ts := by
  induction ts with
  | nil => simp [watch]
  | cons t _ ih => cases h : t.job <;> simp [watch, h, ih]

theorem watch_chain (ts : List (Test k V)) : (watch ts).Pairwise (· ≤ ·) := by
  induction ts with
  | nil => simp [watch]
  | cons t ts ih =>
    cases h : t.job with
    | loose b => simpa [watch, h] using ih
    | fixed z =>
      rw [watch, h]
      apply List.pairwise_cons.mpr
      refine ⟨fun _ _ => bot_le, List.pairwise_map.mpr ?_⟩
      exact ih.imp (fun hab => sup_le_sup_right hab _)

def signature (H L : Plane k V) : ℕ := ht (H ⊔ L)

def records (H : Plane k V) (w : List (Plane k V)) (d : Plane k V → ℕ) : Prop :=
  ∀ L ∈ w, d L = signature H L

theorem ordinary_height {H : Plane k V} {ts : List (Test k V)} {d : Plane k V → ℕ}
    (hr : records H (watch ts) d) : d ⊥ = ht H := by
  simpa [signature] using hr _ (watch_bot ts)

theorem fixed_records (H : Plane k V) (z : V) (ts : List (Test k V))
    (d r : Plane k V → ℕ)
    (hr : records H (⊥ :: (watch ts).map (fun L => adjoin L z)) d) :
    records (adjoin H z) (watch ts) r ↔ ∀ L ∈ watch ts, r L = d (adjoin L z) := by
  unfold records
  apply forall_congr'
  intro L
  apply forall_congr'
  intro hL
  rw [hr (adjoin L z) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨L, hL, rfl⟩))]
  simp only [signature, adjoin, sup_assoc, sup_comm (k ∙ z) L]

end Ramification
