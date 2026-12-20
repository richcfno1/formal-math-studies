import Five.E45.Proof
import Five.E46.Proof
import Five.Paper

namespace Five
open LimitWords

/-- The first table contains exactly forty-four length-five words and one
length-fifty word. Every entry occurs in every complete image block. -/
theorem witnesses :
    (∃ u : Stream 5, Dejean u ∧ Counts u 45 ∧
      ∀ w, w ∈ E45.c.table ↔ Critical u w) ∧
    (∃ u : Stream 5, Dejean u ∧ Counts u 46 ∧ OnlyShortest u ∧
      ∀ w, w ∈ E46.c.table ↔ Critical u w) := by
  obtain ⟨x,ok⟩ := source_exists
  let v : Image E45.c := ⟨x,ok,E45.checked⟩
  let w : Image E46.c := ⟨x,ok,E46.checked⟩
  exact ⟨⟨v.output,v.avoids,E45.length ▸ v.counts,v.exact_set⟩,
    ⟨w.output,w.avoids,E46.length ▸ w.counts,w.shortest E46.shortest,w.exact_set⟩⟩

theorem conjecture_4_7 : Conjecture47 := by
  obtain ⟨⟨x,hx,nx,_⟩,⟨y,hy,ny,sh,_⟩⟩ := witnesses
  exact ⟨⟨x,hx,nx⟩,⟨y,hy,ny,sh⟩⟩

/-- Badkobeh, Crochemore and Rao (2014), Conjecture 4.7, using pairs of words. -/
theorem journal : Paper.Conjecture :=
  Paper.translate conjecture_4_7

end Five
