import RadialBlend

/-! Values from the two proved polynomials. Two different starting residues are essential when testing a potential cancellation at step 120. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open Shores.Annual
variable {p q n m d c k : ℕ} {f g : ℕ → ℤ}
variable {a b : ℤ}

set_option maxRecDepth 4096

theorem diffP120x1x5 : tower 120 5 (total grouped) 3=-4 := by
  rw [sample_ok,sample]
  change total grouped (3+4*150) - 5*total grouped (3+4*120) + 10*total grouped (3+4*90) - 10*total grouped (3+4*60) + 5*total grouped (3+4*30) - total grouped (3+4*0)=-4
  rw [valP 150 5975008 (by decide),
    valP 120 2528132 (by decide),
    valP 90 845068 (by decide),
    valP 60 186692 (by decide),
    valP 30 16378 (by decide),
    valP 0 2 (by decide)]
  decide

theorem diffP120x2x5 : tower 120 5 (total grouped) 7=4 := by
  rw [sample_ok,sample]
  change total grouped (3+4*151) - 5*total grouped (3+4*121) + 10*total grouped (3+4*91) - 10*total grouped (3+4*61) + 5*total grouped (3+4*31) - total grouped (3+4*1)=4
  rw [valP 151 6130654 (by decide),
    valP 121 2609900 (by decide),
    valP 91 881084 (by decide),
    valP 61 198330 (by decide),
    valP 31 18264 (by decide),
    valP 1 10 (by decide)]
  decide

theorem diffP240x1x4 : tower 240 4 (total grouped) 3=3240000 := by
  rw [fourth_sample]
  change total grouped (3+4*240) - 4*total grouped (3+4*180) + 6*total grouped (3+4*120) - 4*total grouped (3+4*60) + total grouped (3+4*0)=3240000
  rw [valP 240 37327262 (by decide),
    valP 180 12127322 (by decide),
    valP 120 2528132 (by decide),
    valP 60 186692 (by decide),
    valP 0 2 (by decide)]
  decide

theorem diffP240x1x3 : tower 240 3 (total grouped) 3=5103000 := by
  rw [third_sample]
  change total grouped (3+4*180) - 3*total grouped (3+4*120) + 3*total grouped (3+4*60) - total grouped (3+4*0)=5103000
  rw [valP 180 12127322 (by decide),
    valP 120 2528132 (by decide),
    valP 60 186692 (by decide),
    valP 0 2 (by decide)]
  decide

theorem diffR120x1x5 : tower 120 5 (total reduced) 3=-4 := by
  rw [sample_ok,sample]
  change total reduced (3+4*150) - 5*total reduced (3+4*120) + 10*total reduced (3+4*90) - 10*total reduced (3+4*60) + 5*total reduced (3+4*30) - total reduced (3+4*0)=-4
  rw [valR 150 5910888 (by decide),
    valR 120 2495496 (by decide),
    valR 90 831436 (by decide),
    valR 60 182734 (by decide),
    valR 30 15914 (by decide),
    valR 0 2 (by decide)]
  decide

theorem diffR120x2x5 : tower 120 5 (total reduced) 7=12 := by
  rw [sample_ok,sample]
  change total reduced (3+4*151) - 5*total reduced (3+4*121) + 10*total reduced (3+4*91) - 10*total reduced (3+4*61) + 5*total reduced (3+4*31) - total reduced (3+4*1)=12
  rw [valR 151 6065252 (by decide),
    valR 121 2576448 (by decide),
    valR 91 866998 (by decide),
    valR 61 194174 (by decide),
    valR 31 17754 (by decide),
    valR 1 10 (by decide)]
  decide

theorem diffR240x1x4 : tower 240 4 (total reduced) 3=3240000 := by
  rw [fourth_sample]
  change total reduced (3+4*240) - 4*total reduced (3+4*180) + 6*total reduced (3+4*120) - 4*total reduced (3+4*60) + total reduced (3+4*0)=3240000
  rw [valR 240 37062310 (by decide),
    valR 180 12016088 (by decide),
    valR 120 2495496 (by decide),
    valR 60 182734 (by decide),
    valR 0 2 (by decide)]
  decide

theorem diffR240x1x3 : tower 240 3 (total reduced) 3=5077800 := by
  rw [third_sample]
  change total reduced (3+4*180) - 3*total reduced (3+4*120) + 3*total reduced (3+4*60) - total reduced (3+4*0)=5077800
  rw [valR 180 12016088 (by decide),
    valR 120 2495496 (by decide),
    valR 60 182734 (by decide),
    valR 0 2 (by decide)]
  decide

end Radial
end Hex.Honey
