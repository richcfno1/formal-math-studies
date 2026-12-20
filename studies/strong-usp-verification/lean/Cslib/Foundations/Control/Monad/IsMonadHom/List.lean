/-
Copyright (c) 2026 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser

Local adaptation: keep only the foldlM theorem used by CoinTape. This needs
only the public list interface of Lean's standard library.
-/
module

public import Cslib.Foundations.Control.Monad.IsMonadHom
import Init.Data.List.Control

public section

namespace Cslib
namespace IsMonadHom

universe u um un v
variable {m : Type u → Type um} {n : Type u → Type un}
variable [Monad m] [Monad n]

@[grind .]
theorem map_listFoldlM {F : ∀ {α}, m α → n α} (hf : IsMonadHom m n F)
    {s : Type u} {α : Type v} (f : s → α → m s) (init : s) (l : List α) :
    F (l.foldlM f init) = l.foldlM (fun s a => F (f s a)) init := by
  induction l generalizing init with grind [List.foldlM]

end IsMonadHom
end Cslib
