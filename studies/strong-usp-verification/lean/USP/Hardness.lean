import USP.Time

namespace SUSP
open Cslib Cslib.Complexity

theorem compile_correct (I : ThreeDMInstance) :
    I ∈ ThreeDM ↔ compilePuzzle I ∈ Cert.nonStrong := by
  change I ∈ ThreeDM ↔ ∃ w, Cert.check (compilePuzzle I).2 (compilePuzzle I).1 w = true
  unfold compilePuzzle
  rw [reduce_correct, hasPM_map_inputEdges_iff]
  apply and_congr Iff.rfl
  apply exists_congr
  intro M
  exact ⟨fun h => ⟨h.subset_triples,h.perm_w,h.perm_x,h.perm_y⟩,
    fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩

theorem failure_reduction :
    PolyTimeReducible encThreeDM Cert.encTable ThreeDM Cert.nonStrong :=
  ⟨compilePuzzle,compile_time,compile_correct⟩

theorem failure_complete : NPComplete Cert.encTable Cert.nonStrong :=
  ⟨Cert.nonStrong_mem_NP, fun {_} enc L hL =>
    (ThreeDM_npHard enc L hL).trans failure_reduction⟩

end SUSP
