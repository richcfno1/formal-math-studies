import Expansion
import Rows

namespace ColoredF5
open Finset
variable {V : Type} [DecidableEq V] {S : Finset V} {w : Weight V}

set_option maxHeartbeats 1500000 in
theorem Good.fixed5 (h : Good w) {a b c d e : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d)
    (hce : c ≠ e) (hde : d ≠ e)
    (r : w {a,b,c} = 2) (high : 12 ≤ mass w {a,b,c,d,e}) :
    mass w {a,b,c,d,e} = 12 ∧ doubled w {a,b,c,d,e} := by
  have acb : ({a,c,b} : Finset V) = {a,b,c} := by rw [pair_comm c b]
  have aed : ({a,e,d} : Finset V) = {a,d,e} := by rw [pair_comm e d]
  have bad : ({b,a,d} : Finset V) = {a,b,d} := by rw [insert_comm b a]
  have bae : ({b,a,e} : Finset V) = {a,b,e} := by rw [insert_comm b a]
  have bca : ({b,c,a} : Finset V) = {a,b,c} := by rw [pair_comm c a,insert_comm b a]
  have bed : ({b,e,d} : Finset V) = {b,d,e} := by rw [pair_comm e d]
  have cda : ({c,d,a} : Finset V) = {a,c,d} := by rw [pair_comm d a,insert_comm c a]
  have cdb : ({c,d,b} : Finset V) = {b,c,d} := by rw [pair_comm d b,insert_comm c b]
  have cea : ({c,e,a} : Finset V) = {a,c,e} := by rw [pair_comm e a,insert_comm c a]
  have ceb : ({c,e,b} : Finset V) = {b,c,e} := by rw [pair_comm e b,insert_comm c b]
  have ced : ({c,e,d} : Finset V) = {c,d,e} := by rw [pair_comm e d]
  have dea : ({d,e,a} : Finset V) = {a,d,e} := by rw [pair_comm e a,insert_comm d a]
  have deb : ({d,e,b} : Finset V) = {b,d,e} := by rw [pair_comm e b,insert_comm d b]
  have dec : ({d,e,c} : Finset V) = {c,d,e} := by rw [pair_comm e c,insert_comm d c]
  have s := mass5 w hab hac had hae hbc hbd hbe hcd hce hde
  have v := five_rows
    (h.bound {b,c,d}) (h.bound {a,c,d}) (h.bound {a,b,d})
    (h.bound {b,c,e}) (h.bound {a,c,e}) (h.bound {a,b,e})
    (h.bound {a,d,e}) (h.bound {b,d,e}) (h.bound {c,d,e})
    (avoid_left (show legal (w {a,b,c}) (w {b,c,d}) (w {a,d,e}) from
      by simpa only [bca] using (h.rule b c a d e ⟨hbc,hab.symm,hbd,hbe,hac.symm,hcd,hce,had,hae,hde⟩)) r)
    (avoid_left (show legal (w {a,b,c}) (w {b,c,e}) (w {a,d,e}) from
      by simpa only [bca,aed] using (h.rule b c a e d ⟨hbc,hab.symm,hbe,hbd,hac.symm,hce,hcd,hae,had,hde.symm⟩)) r)
    (avoid_left (show legal (w {a,b,c}) (w {a,c,d}) (w {b,d,e}) from
      by simpa only [acb] using (h.rule a c b d e ⟨hac,hab,had,hae,hbc.symm,hcd,hce,hbd,hbe,hde⟩)) r)
    (avoid_left (show legal (w {a,b,c}) (w {a,c,e}) (w {b,d,e}) from
      by simpa only [acb,bed] using (h.rule a c b e d ⟨hac,hab,hae,had,hbc.symm,hce,hcd,hbe,hbd,hde.symm⟩)) r)
    (avoid_left (show legal (w {a,b,c}) (w {a,b,d}) (w {c,d,e}) from
      by exact (h.rule a b c d e ⟨hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde⟩)) r)
    (avoid_left (show legal (w {a,b,c}) (w {a,b,e}) (w {c,d,e}) from
      by simpa only [ced] using (h.rule a b c e d ⟨hab,hac,hae,had,hbc,hbe,hbd,hce,hcd,hde.symm⟩)) r)
    (avoid_right (show legal (w {a,d,e}) (w {b,d,e}) (w {a,b,c}) from
      by simpa only [dea,deb] using (h.rule d e a b c ⟨hde,had.symm,hbd.symm,hcd.symm,hae.symm,hbe.symm,hce.symm,hab,hac,hbc⟩)) r)
    (avoid_right (show legal (w {a,d,e}) (w {c,d,e}) (w {a,b,c}) from
      by simpa only [dea,dec,acb] using (h.rule d e a c b ⟨hde,had.symm,hcd.symm,hbd.symm,hae.symm,hce.symm,hbe.symm,hac,hab,hbc.symm⟩)) r)
    (avoid_right (show legal (w {b,d,e}) (w {c,d,e}) (w {a,b,c}) from
      by simpa only [deb,dec,bca] using (h.rule d e b c a ⟨hde,hbd.symm,hcd.symm,had.symm,hbe.symm,hce.symm,hae.symm,hbc,hab.symm,hac.symm⟩)) r)
    (show legal (w {b,c,d}) (w {a,c,d}) (w {a,b,e}) from
      by simpa only [cdb,cda,bae] using (h.rule c d b a e ⟨hcd,hbc.symm,hac.symm,hce,hbd.symm,had.symm,hde,hab.symm,hbe,hae⟩))
    (show legal (w {b,c,e}) (w {a,c,e}) (w {a,b,d}) from
      by simpa only [ceb,cea,bad] using (h.rule c e b a d ⟨hce,hbc.symm,hac.symm,hcd,hbe.symm,hae.symm,hde.symm,hab.symm,hbd,had⟩)) (by omega)
  have exactMass : mass w {a,b,c,d,e} = 12 := by omega
  refine ⟨exactMass,?_⟩
  rcases v.2 with eq|eq|eq
  · refine h.doubled_of_erase (v := a) (by simp) ?_ ?_
    · rw [exactMass]
      simp [card_insert_of_notMem,hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde]; decide
    · rw [show ({a,b,c,d,e} : Finset V).erase a = {b,c,d,e} by
        ext u; simp only [mem_erase,mem_insert,mem_singleton]; grind,
        mass4 w hbc hbd hbe hcd hce hde]
      omega
  · refine h.doubled_of_erase (v := b) (by simp) ?_ ?_
    · rw [exactMass]
      simp [card_insert_of_notMem,hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde]; decide
    · rw [show ({a,b,c,d,e} : Finset V).erase b = {a,c,d,e} by
        ext u; simp only [mem_erase,mem_insert,mem_singleton]; grind,
        mass4 w hac had hae hcd hce hde]
      omega
  · refine h.doubled_of_erase (v := c) (by simp) ?_ ?_
    · rw [exactMass]
      simp [card_insert_of_notMem,hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde]; decide
    · rw [show ({a,b,c,d,e} : Finset V).erase c = {a,b,d,e} by
        ext u; simp only [mem_erase,mem_insert,mem_singleton]; grind,
        mass4 w hab had hae hbd hbe hde]
      omega

end ColoredF5
