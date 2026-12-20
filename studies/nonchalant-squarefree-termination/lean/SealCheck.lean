import Rules
namespace Nonchalant
open List
set_option maxRecDepth 8192
set_option maxHeartbeats 50000000

def gapsB := allN fun i =>
  (range ((tile i).length+1)).all fun q => allN fun b =>
    !(freeB (ins (tile i) q b)) ||
      ((q==0 && !(i==11)) || (q==(tile i).length && !(i==12)) ||
        (i==10 && (decide (q<38) || (q==38 && b==1))))

def seamsB := allN fun i => allN fun j =>
  !edge i j || allN fun b => !(freeB (ins (tile i++tile j) (tile i).length b))

theorem gap_test : gapsB=true := by decide +kernel
theorem seam_test : seamsB=true := by decide +kernel

end Nonchalant
