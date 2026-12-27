import Flags
noncomputable section
open scoped Classical
open Submodule Module
namespace Ramification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def weight [Fintype k] (B : Plane k V) (d : Plane k V → ℕ) (t : Test k V)
    (ts : List (Test k V)) : ℕ :=
  match t.job with
  | .fixed z => if ∀ L ∈ watch ts, t.after L = d (adjoin L z) then 1 else 0
  | .loose b => tally (volume b)
      (fun L => capacity b (B ⊔ L ⊔ b.room) (d L)) d t.after (watch ts) 0

variable [Fintype V]

def lot (H : Plane k V) (t : Test k V) (ts : List (Test k V)) : Finset V :=
  (values t.job).filter fun x => records (adjoin H x) (watch ts) t.after

theorem nested_bins (H : Plane k V) (b : Band k V) :
    Monotone (fun L => bins b (H ⊔ L)) := by
  intro L J h x hx
  rw [mem_bins] at hx ⊢
  exact ⟨(sup_le_sup_left h H) hx.1, hx.2⟩

theorem bounded_bins (H : Plane k V) (b : Band k V) (L : Plane k V) :
    bins b (H ⊔ L) ⊆ bins b ⊤ := by
  intro x hx
  rw [mem_bins] at hx ⊢
  exact ⟨trivial, hx.2⟩

theorem lot_loose (H : Plane k V) (d : Plane k V → ℕ) (t : Test k V)
    (ts : List (Test k V)) (b : Band k V) (he : t.job = .loose b)
    (hr : records H (watch ts) d) :
    lot H t ts = (bins b ⊤).filter
      (fits (fun L => bins b (H ⊔ L)) d t.after (watch ts)) := by
  rw [lot, he, values]
  apply Finset.filter_congr
  intro x hx
  have ha := ((mem_bins _ _ _).mp hx).2
  unfold fits records
  apply forall_congr'
  intro L
  apply forall_congr'
  intro hL
  rw [hr L hL]
  simp only [signature, adjoin_exchange, ht_adjoin, mem_bins, ha, and_true]

theorem weight_count [Fintype k] (H B : Plane k V) (d : Plane k V → ℕ) (t : Test k V)
    (ts : List (Test k V)) (hr : records H (watch (t :: ts)) d)
    (ha : aligned H B (t :: ts)) : (lot H t ts).card = weight B d t ts := by
  cases he : t.job with
  | fixed z =>
    rw [watch, he] at hr
    rw [lot, weight, he, values, Finset.filter_singleton]
    simp [fixed_records H z ts d t.after hr, apply_ite Finset.card]
  | loose b =>
    rw [watch, he] at hr
    rw [lot_loose H d t ts b he hr, weight, he]
    have hcap (L : Plane k V) (hL : L ∈ watch ts) :
        (bins b (H ⊔ L)).card = capacity b (B ⊔ L ⊔ b.room) (d L) := by
      rw [hr L hL, signature]
      apply capacity_eq
      rw [sup_right_comm, ha t (by simp) b he, sup_right_comm]
    simpa only [full_bin] using tally_count (bins b ⊤) (fun L => bins b (H ⊔ L))
      (fun L => capacity b (B ⊔ L ⊔ b.room) (d L)) d t.after
      (nested_bins H b) (bounded_bins H b) (watch ts) hcap (watch_chain ts)

end Ramification
