import Edges
namespace Nonchalant
open List

def neighborhood (a : Tile) : Bool := freeB (tile a) &&
  allN fun b => !edge a b || (freeB (tile a++tile b) &&
    allN fun d => !edge b d || freeB (tile a++tile b++tile d))

set_option maxRecDepth 8192
set_option maxHeartbeats 50000000
theorem neighborhoods : allN neighborhood=true := by decide +kernel

theorem Path.localCheck {w : Walk} (p : Path w) : Local tile w := by
  have h := neighborhoods
  simp only [neighborhood,allN_spec,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,free_spec] at h
  intro z inf cap
  cases z with
  | nil => exact (free_spec _).mp (by decide)
  | cons a z =>
    cases z with
    | nil => simpa using (h a).1
    | cons b z =>
      have u : edge a b = true := p.pair a b ((show [a,b] <:+: _ from ⟨[],z,rfl⟩).trans inf)
      have f := ((h a).2 b).resolve_left (fun q => q u)
      cases z with
      | nil => simpa using f.1
      | cons d z =>
        have v : edge b d = true := p.pair b d ((show [b,d] <:+: _ from ⟨[a],z,rfl⟩).trans inf)
        have q : z=[] := by simp at cap;simpa using cap
        subst z
        simpa [append_assoc] using (f.2 d).resolve_left (fun q => q v)
end Nonchalant
