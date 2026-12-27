import BillPackets
import ExtraRates

/-! Check the packet decomposition against the sorted bills.
The kernel reads the actual tag lists for the three regions. -/
namespace Hex.Honey.Charge
open Polynomial Frontier Mode
local notation "X₀" => (X : ℕ[X])

open World

def fourP : Strip Poly := ⟨[0,0,2,2],[0,1,1],[0,2]⟩
def sixP : Strip Poly := ⟨[0,0,0,6,14,10,2],[0,0,0,4,4],[0,0,4,4]⟩
def eightP : Strip Poly := ⟨[0,0,0,0,14,30,18,2],[0,0,0,0,8,8],[0,0,0,8,8]⟩

def sixAtEnd : Strip Poly := ⟨[0,0,0,10,22,14,2],[0,0,0,4,4],[0,0,4,4]⟩
def eightAtEnd : Strip Poly := ⟨[0,0,0,0,22,46,26,2],[0,0,0,0,8,8],[0,0,0,8,8]⟩

set_option maxRecDepth 14000
set_option maxHeartbeats 12000000

theorem four_packets : innerBills false true=blockInside fourP := by decide +kernel
theorem six_packets : innerBills false false=blockInside sixP := by decide +kernel
theorem eight_packets : innerBills true false=blockInside eightP := by decide +kernel
theorem six_end : lastBills false false=blockEnd sixAtEnd := by decide +kernel
theorem eight_end : lastBills true false=blockEnd eightAtEnd := by decide +kernel

end Hex.Honey.Charge
