import AnnualUpper

/-! Four failed fifth differences at the same starting order. All values in the witnesses come from closed expressions proved for every order. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Annual
variable {p q n d m x y : ℕ} {f g : ℕ → ℤ}

set_option maxRecDepth 4096

theorem valP (i : ℕ) (z : ℤ) (e : formP (i+1)=192*z) : total grouped (3+4*i)=z := by
  rw [total,if_pos (show (3+4*i+3)%4=2 by omega),show (3+4*i+3)/4=i+1 by omega]
  have := formP_exact (i+1)
  omega

theorem fails8 : ¬ Stops 8 5 (total grouped) := by
  intro g
  have b := g 3
  rw [sample_ok,sample] at b
  change total grouped (3+4*10) - 5*total grouped (3+4*8) + 10*total grouped (3+4*6) - 10*total grouped (3+4*4) + 5*total grouped (3+4*2) - total grouped (3+4*0)=0 at b
  rw [valP 10 648 (by decide),
    valP 8 376 (by decide),
    valP 6 196 (by decide),
    valP 4 86 (by decide),
    valP 2 26 (by decide),
    valP 0 2 (by decide)] at b
  omega

theorem valR (i : ℕ) (z : ℤ) (e : formR (i+1)=2880*z) : total reduced (3+4*i)=z := by
  rw [total,if_pos (show (3+4*i+3)%4=2 by omega),show (3+4*i+3)/4=i+1 by omega]
  have := formR_exact (i+1)
  omega

theorem fails120 : ¬ Stops 120 5 (total reduced) := by
  intro g
  have b := g 3
  rw [sample_ok,sample] at b
  change total reduced (3+4*150) - 5*total reduced (3+4*120) + 10*total reduced (3+4*90) - 10*total reduced (3+4*60) + 5*total reduced (3+4*30) - total reduced (3+4*0)=0 at b
  rw [valR 150 5910888 (by decide),
    valR 120 2495496 (by decide),
    valR 90 831436 (by decide),
    valR 60 182734 (by decide),
    valR 30 15914 (by decide),
    valR 0 2 (by decide)] at b
  omega

theorem fails80 : ¬ Stops 80 5 (total reduced) := by
  intro g
  have b := g 3
  rw [sample_ok,sample] at b
  change total reduced (3+4*100) - 5*total reduced (3+4*80) + 10*total reduced (3+4*60) - 10*total reduced (3+4*40) + 5*total reduced (3+4*20) - total reduced (3+4*0)=0 at b
  rw [valR 100 1241128 (by decide),
    valR 80 532896 (by decide),
    valR 60 182734 (by decide),
    valR 40 42576 (by decide),
    valR 20 4354 (by decide),
    valR 0 2 (by decide)] at b
  omega

theorem fails48 : ¬ Stops 48 5 (total reduced) := by
  intro g
  have b := g 3
  rw [sample_ok,sample] at b
  change total reduced (3+4*60) - 5*total reduced (3+4*48) + 10*total reduced (3+4*36) - 10*total reduced (3+4*24) + 5*total reduced (3+4*12) - total reduced (3+4*0)=0 at b
  rw [valR 60 182734 (by decide),
    valR 48 81250 (by decide),
    valR 36 29530 (by decide),
    valR 24 7686 (by decide),
    valR 12 1016 (by decide),
    valR 0 2 (by decide)] at b
  omega

end Shores.Annual
end Hex.Honey
