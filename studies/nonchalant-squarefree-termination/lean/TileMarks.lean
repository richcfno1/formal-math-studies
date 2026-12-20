import Tiles
namespace Nonchalant
set_option maxRecDepth 8192
set_option maxHeartbeats 30000000
theorem tileCoding : Coding tile tag startLen endLen :=
  checked tile tag _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Nonchalant
