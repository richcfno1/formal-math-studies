import Expansion
import Rows

namespace ColoredF5
open Finset
variable {V : Type} [DecidableEq V] {S : Finset V} {w : Weight V}

set_option maxHeartbeats 1500000 in
theorem Good.fixed6 (h : Good w) {a b c d e f : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (haf : a ≠ f) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hbf : b ≠ f) (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (r : w {a,b,c} = 2) (high : 20 ≤ mass w {a,b,c,d,e,f}) :
    mass w {a,b,c,d,e,f} = 20 ∧ doubled w {a,b,c,d,e,f} := by
  have acb : ({a,c,b} : Finset V) = {a,b,c} := by rw [pair_comm c b]
  have aed : ({a,e,d} : Finset V) = {a,d,e} := by rw [pair_comm e d]
  have afd : ({a,f,d} : Finset V) = {a,d,f} := by rw [pair_comm f d]
  have afe : ({a,f,e} : Finset V) = {a,e,f} := by rw [pair_comm f e]
  have bae : ({b,a,e} : Finset V) = {a,b,e} := by rw [insert_comm b a]
  have bca : ({b,c,a} : Finset V) = {a,b,c} := by rw [pair_comm c a,insert_comm b a]
  have bed : ({b,e,d} : Finset V) = {b,d,e} := by rw [pair_comm e d]
  have bfd : ({b,f,d} : Finset V) = {b,d,f} := by rw [pair_comm f d]
  have bfe : ({b,f,e} : Finset V) = {b,e,f} := by rw [pair_comm f e]
  have cda : ({c,d,a} : Finset V) = {a,c,d} := by rw [pair_comm d a,insert_comm c a]
  have cdb : ({c,d,b} : Finset V) = {b,c,d} := by rw [pair_comm d b,insert_comm c b]
  have ced : ({c,e,d} : Finset V) = {c,d,e} := by rw [pair_comm e d]
  have cfd : ({c,f,d} : Finset V) = {c,d,f} := by rw [pair_comm f d]
  have cfe : ({c,f,e} : Finset V) = {c,e,f} := by rw [pair_comm f e]
  have dfe : ({d,f,e} : Finset V) = {d,e,f} := by rw [pair_comm f e]
  have efa : ({e,f,a} : Finset V) = {a,e,f} := by rw [pair_comm f a,insert_comm e a]
  have efb : ({e,f,b} : Finset V) = {b,e,f} := by rw [pair_comm f b,insert_comm e b]
  have efc : ({e,f,c} : Finset V) = {c,e,f} := by rw [pair_comm f c,insert_comm e c]
  have efd : ({e,f,d} : Finset V) = {d,e,f} := by rw [pair_comm f d,insert_comm e d]
  have s := mass6 w hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef
  have rowa := six_row
    (h.bound {b,c,d}) (h.bound {b,c,e}) (h.bound {b,c,f})
    (h.bound {a,e,f}) (h.bound {a,d,f}) (h.bound {a,d,e})
    (avoid_left (show legal (w {a,b,c}) (w {b,c,d}) (w {a,d,f}) from
      by simpa only [bca] using (h.rule b c a d f ⟨hbc,hab.symm,hbd,hbf,hac.symm,hcd,hcf,had,haf,hdf⟩)) r)
    (avoid_left (show legal (w {a,b,c}) (w {b,c,d}) (w {a,d,e}) from
      by simpa only [bca] using (h.rule b c a d e ⟨hbc,hab.symm,hbd,hbe,hac.symm,hcd,hce,had,hae,hde⟩)) r)
    (avoid_left (show legal (w {a,b,c}) (w {b,c,e}) (w {a,e,f}) from
      by simpa only [bca] using (h.rule b c a e f ⟨hbc,hab.symm,hbe,hbf,hac.symm,hce,hcf,hae,haf,hef⟩)) r)
    (avoid_left (show legal (w {a,b,c}) (w {b,c,e}) (w {a,d,e}) from
      by simpa only [bca,aed] using (h.rule b c a e d ⟨hbc,hab.symm,hbe,hbd,hac.symm,hce,hcd,hae,had,hde.symm⟩)) r)
    (avoid_left (show legal (w {a,b,c}) (w {b,c,f}) (w {a,e,f}) from
      by simpa only [bca,afe] using (h.rule b c a f e ⟨hbc,hab.symm,hbf,hbe,hac.symm,hcf,hce,haf,hae,hef.symm⟩)) r)
    (avoid_left (show legal (w {a,b,c}) (w {b,c,f}) (w {a,d,f}) from
      by simpa only [bca,afd] using (h.rule b c a f d ⟨hbc,hab.symm,hbf,hbd,hac.symm,hcf,hcd,haf,had,hdf.symm⟩)) r)
    (show legal (w {b,c,d}) (w {b,c,e}) (w {d,e,f}) from
      by exact (h.rule b c d e f ⟨hbc,hbd,hbe,hbf,hcd,hce,hcf,hde,hdf,hef⟩))
    (show legal (w {b,c,d}) (w {b,c,f}) (w {d,e,f}) from
      by simpa only [dfe] using (h.rule b c d f e ⟨hbc,hbd,hbf,hbe,hcd,hcf,hce,hdf,hde,hef.symm⟩))
    (show legal (w {b,c,e}) (w {b,c,f}) (w {d,e,f}) from
      by simpa only [efd] using (h.rule b c e f d ⟨hbc,hbe,hbf,hbd,hce,hcf,hcd,hef,hde.symm,hdf.symm⟩))
  have rowb := six_row
    (h.bound {a,c,d}) (h.bound {a,c,e}) (h.bound {a,c,f})
    (h.bound {b,e,f}) (h.bound {b,d,f}) (h.bound {b,d,e})
    (avoid_left (show legal (w {a,b,c}) (w {a,c,d}) (w {b,d,f}) from
      by simpa only [acb] using (h.rule a c b d f ⟨hac,hab,had,haf,hbc.symm,hcd,hcf,hbd,hbf,hdf⟩)) r)
    (avoid_left (show legal (w {a,b,c}) (w {a,c,d}) (w {b,d,e}) from
      by simpa only [acb] using (h.rule a c b d e ⟨hac,hab,had,hae,hbc.symm,hcd,hce,hbd,hbe,hde⟩)) r)
    (avoid_left (show legal (w {a,b,c}) (w {a,c,e}) (w {b,e,f}) from
      by simpa only [acb] using (h.rule a c b e f ⟨hac,hab,hae,haf,hbc.symm,hce,hcf,hbe,hbf,hef⟩)) r)
    (avoid_left (show legal (w {a,b,c}) (w {a,c,e}) (w {b,d,e}) from
      by simpa only [acb,bed] using (h.rule a c b e d ⟨hac,hab,hae,had,hbc.symm,hce,hcd,hbe,hbd,hde.symm⟩)) r)
    (avoid_left (show legal (w {a,b,c}) (w {a,c,f}) (w {b,e,f}) from
      by simpa only [acb,bfe] using (h.rule a c b f e ⟨hac,hab,haf,hae,hbc.symm,hcf,hce,hbf,hbe,hef.symm⟩)) r)
    (avoid_left (show legal (w {a,b,c}) (w {a,c,f}) (w {b,d,f}) from
      by simpa only [acb,bfd] using (h.rule a c b f d ⟨hac,hab,haf,had,hbc.symm,hcf,hcd,hbf,hbd,hdf.symm⟩)) r)
    (show legal (w {a,c,d}) (w {a,c,e}) (w {d,e,f}) from
      by exact (h.rule a c d e f ⟨hac,had,hae,haf,hcd,hce,hcf,hde,hdf,hef⟩))
    (show legal (w {a,c,d}) (w {a,c,f}) (w {d,e,f}) from
      by simpa only [dfe] using (h.rule a c d f e ⟨hac,had,haf,hae,hcd,hcf,hce,hdf,hde,hef.symm⟩))
    (show legal (w {a,c,e}) (w {a,c,f}) (w {d,e,f}) from
      by simpa only [efd] using (h.rule a c e f d ⟨hac,hae,haf,had,hce,hcf,hcd,hef,hde.symm,hdf.symm⟩))
  have rowc := six_row
    (h.bound {a,b,d}) (h.bound {a,b,e}) (h.bound {a,b,f})
    (h.bound {c,e,f}) (h.bound {c,d,f}) (h.bound {c,d,e})
    (avoid_left (show legal (w {a,b,c}) (w {a,b,d}) (w {c,d,f}) from
      by exact (h.rule a b c d f ⟨hab,hac,had,haf,hbc,hbd,hbf,hcd,hcf,hdf⟩)) r)
    (avoid_left (show legal (w {a,b,c}) (w {a,b,d}) (w {c,d,e}) from
      by exact (h.rule a b c d e ⟨hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde⟩)) r)
    (avoid_left (show legal (w {a,b,c}) (w {a,b,e}) (w {c,e,f}) from
      by exact (h.rule a b c e f ⟨hab,hac,hae,haf,hbc,hbe,hbf,hce,hcf,hef⟩)) r)
    (avoid_left (show legal (w {a,b,c}) (w {a,b,e}) (w {c,d,e}) from
      by simpa only [ced] using (h.rule a b c e d ⟨hab,hac,hae,had,hbc,hbe,hbd,hce,hcd,hde.symm⟩)) r)
    (avoid_left (show legal (w {a,b,c}) (w {a,b,f}) (w {c,e,f}) from
      by simpa only [cfe] using (h.rule a b c f e ⟨hab,hac,haf,hae,hbc,hbf,hbe,hcf,hce,hef.symm⟩)) r)
    (avoid_left (show legal (w {a,b,c}) (w {a,b,f}) (w {c,d,f}) from
      by simpa only [cfd] using (h.rule a b c f d ⟨hab,hac,haf,had,hbc,hbf,hbd,hcf,hcd,hdf.symm⟩)) r)
    (show legal (w {a,b,d}) (w {a,b,e}) (w {d,e,f}) from
      by exact (h.rule a b d e f ⟨hab,had,hae,haf,hbd,hbe,hbf,hde,hdf,hef⟩))
    (show legal (w {a,b,d}) (w {a,b,f}) (w {d,e,f}) from
      by simpa only [dfe] using (h.rule a b d f e ⟨hab,had,haf,hae,hbd,hbf,hbe,hdf,hde,hef.symm⟩))
    (show legal (w {a,b,e}) (w {a,b,f}) (w {d,e,f}) from
      by simpa only [efd] using (h.rule a b e f d ⟨hab,hae,haf,had,hbe,hbf,hbd,hef,hde.symm,hdf.symm⟩))
  have ab : w {a,e,f} = 0 ∨ w {b,e,f} = 0 :=
    (avoid_right (show legal (w {a,e,f}) (w {b,e,f}) (w {a,b,c}) from
      by simpa only [efa,efb] using (h.rule e f a b c ⟨hef,hae.symm,hbe.symm,hce.symm,haf.symm,hbf.symm,hcf.symm,hab,hac,hbc⟩)) r)
  have ac : w {a,e,f} = 0 ∨ w {c,e,f} = 0 :=
    (avoid_right (show legal (w {a,e,f}) (w {c,e,f}) (w {a,b,c}) from
      by simpa only [efa,efc,acb] using (h.rule e f a c b ⟨hef,hae.symm,hce.symm,hbe.symm,haf.symm,hcf.symm,hbf.symm,hac,hab,hbc.symm⟩)) r)
  have bc : w {b,e,f} = 0 ∨ w {c,e,f} = 0 :=
    (avoid_right (show legal (w {b,e,f}) (w {c,e,f}) (w {a,b,c}) from
      by simpa only [efb,efc,bca] using (h.rule e f b c a ⟨hef,hbe.symm,hce.symm,hae.symm,hbf.symm,hcf.symm,haf.symm,hbc,hab.symm,hac.symm⟩)) r)
  have tail : w {d,e,f} = 0 := by
    by_contra z
    have := six_positive rowa.1 rowb.1 rowc.1 (h.bound _) z rowa.2.2 rowb.2.2 rowc.2.2 ab ac bc
    omega
  have a0 := rowa.1
  have b0 := rowb.1
  have c0 := rowc.1
  have exactMass : mass w {a,b,c,d,e,f} = 20 := by omega
  refine ⟨exactMass,?_⟩
  have block : legal (w {b,c,d}) (w {a,c,d}) (w {a,b,e}) :=
    (show legal (w {b,c,d}) (w {a,c,d}) (w {a,b,e}) from
      by simpa only [cdb,cda,bae] using (h.rule c d b a e ⟨hcd,hbc.symm,hac.symm,hce,hbd.symm,had.symm,hde,hab.symm,hbe,hae⟩))
  unfold legal at block
  have a1 := rowa.2.1 (by omega)
  have b1 := rowb.2.1 (by omega)
  have c1 := rowc.2.1 (by omega)
  have claim : w {b,c,d} + w {b,c,e} + w {b,c,f} + w {b,e,f} + w {b,d,f} + w {b,d,e} + w {c,e,f} + w {c,d,f} + w {c,d,e} = 0 ∨
      w {a,e,f} + w {a,d,f} + w {a,d,e} + w {a,c,d} + w {a,c,e} + w {a,c,f} + w {c,e,f} + w {c,d,f} + w {c,d,e} = 0 ∨
      w {a,e,f} + w {a,d,f} + w {a,d,e} + w {b,e,f} + w {b,d,f} + w {b,d,e} + w {a,b,d} + w {a,b,e} + w {a,b,f} = 0 := by omega
  rcases claim with eq|eq|eq
  · refine h.doubled_of_erase (v := a) (by simp) ?_ ?_
    · rw [exactMass]
      simp [card_insert_of_notMem,hab,hac,had,hae,haf,hbc,hbd,hbe,hbf,hcd,hce,hcf,hde,hdf,hef]; decide
    · rw [show ({a,b,c,d,e,f} : Finset V).erase a = {b,c,d,e,f} by
        ext u; simp only [mem_erase,mem_insert,mem_singleton]; grind,
        mass5 w hbc hbd hbe hbf hcd hce hcf hde hdf hef]
      omega
  · refine h.doubled_of_erase (v := b) (by simp) ?_ ?_
    · rw [exactMass]
      simp [card_insert_of_notMem,hab,hac,had,hae,haf,hbc,hbd,hbe,hbf,hcd,hce,hcf,hde,hdf,hef]; decide
    · rw [show ({a,b,c,d,e,f} : Finset V).erase b = {a,c,d,e,f} by
        ext u; simp only [mem_erase,mem_insert,mem_singleton]; grind,
        mass5 w hac had hae haf hcd hce hcf hde hdf hef]
      omega
  · refine h.doubled_of_erase (v := c) (by simp) ?_ ?_
    · rw [exactMass]
      simp [card_insert_of_notMem,hab,hac,had,hae,haf,hbc,hbd,hbe,hbf,hcd,hce,hcf,hde,hdf,hef]; decide
    · rw [show ({a,b,c,d,e,f} : Finset V).erase c = {a,b,d,e,f} by
        ext u; simp only [mem_erase,mem_insert,mem_singleton]; grind,
        mass5 w hab had hae haf hbd hbe hbf hde hdf hef]
      omega

end ColoredF5
