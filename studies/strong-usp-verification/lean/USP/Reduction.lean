import USP.Table
import USP.Index

namespace SUSP

def reduce (s : ℕ) (ts : List Triple) : ℕ × Cert.Table :=
  let n := dim s
  (6 + n * 7 + n * n, writeTable n (rawEdge s ts))

theorem dim_min (s : ℕ) : 2 ≤ dim s := by
  simp only [dim]
  have : 0 < (s+1)*((s+1)*(s+1)) := by positivity
  omega

theorem induced (s : ℕ) (ts : List Triple) :
    graph (dim s) (rawEdge s ts) =
    (fun i j k => linearize (inputEdges s ts) (decode s i) (decode s j) (decode s k)) :=
  funext fun i => funext fun j => funext fun k => propext (rawEdge_spec s ts i j k)

theorem encoded_linear (s : ℕ) (ts : List Triple) :
    Linear (graph (dim s) (rawEdge s ts)) := by
  rw [induced]
  have h := linearize_linear (inputEdges s ts)
  exact ⟨fun a b => (decode s).injective (h.xy a b),
    fun a b => (decode s).injective (h.yz a b), fun a b => (decode s).injective (h.xz a b)⟩

theorem strong_reduction (s : ℕ) (ts : List Triple) :
    Strong (digits (dim s) (rawEdge s ts)) ↔ ¬ HasPM (inputEdges s ts) := by
  have H := rotation (dim_min s)
  have : NeZero (dim s) := ⟨by have := dim_min s; omega⟩
  rw [digits, extraction (finRotate (dim s)) H.1 H.2 _ (encoded_linear s ts),
      induced, relabel, linearize_iff]

theorem reduce_correct (s : ℕ) (ts : List Triple) :
    (∃ w, Cert.check (reduce s ts).2 (reduce s ts).1 w = true) ↔ HasPM (inputEdges s ts) := by
  simp only [reduce, write_spec, ← colList_len]
  rw [← Cert.certificate_iff (color_injective _ _) (rowList_nodup _) (rowList_all _)
      (colList_all _), strong_reduction, not_not]

end SUSP
