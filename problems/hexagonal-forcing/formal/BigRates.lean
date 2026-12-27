import LocalPalette
import Checks5x0
import Checks5x5
import Checks5x22
import Checks5x23
import Checks6x0
import Checks6x2
import Checks6x6
import Checks6x8
import Checks6x9
import Checks6x10
import Checks6x23
import Checks6x105
import Checks6x108
import Checks6x109
import Checks6x112

/-! Generated from the two largest groups of the nineteen-tile catalogue. -/
namespace Hex.Honey.Charge
open Hex.Honey.Grow
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

theorem ten_rates : OnStock (fun A => RateTest A 5 tenAtEnd tenP) tenBank := by
  rw [show tenBank=[fig5_0,fig5_5,fig5_22,fig5_23] by decide +kernel]
  exact OnStock.cons Checks5x0.result (
    OnStock.cons Checks5x5.result (
    OnStock.cons Checks5x22.result (
    OnStock.cons Checks5x23.result (
    OnStock.nil _))))

theorem dozen_rates : OnStock (fun A => RateTest A 6 dozenAtEnd dozenP) dozenBank := by
  rw [show dozenBank=[fig6_0,fig6_2,fig6_6,fig6_8,fig6_9,fig6_10,fig6_23,fig6_105,fig6_108,fig6_109,fig6_112] by decide +kernel]
  exact OnStock.cons Checks6x0.result (
    OnStock.cons Checks6x2.result (
    OnStock.cons Checks6x6.result (
    OnStock.cons Checks6x8.result (
    OnStock.cons Checks6x9.result (
    OnStock.cons Checks6x10.result (
    OnStock.cons Checks6x23.result (
    OnStock.cons Checks6x105.result (
    OnStock.cons Checks6x108.result (
    OnStock.cons Checks6x109.result (
    OnStock.cons Checks6x112.result (
    OnStock.nil _)))))))))))

end Hex.Honey.Charge
