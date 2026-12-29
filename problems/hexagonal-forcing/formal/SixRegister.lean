import BankSlimData
import SoloLow

/-! Verified row counts up to the first mass contributed by several
regions. Separate the data calculations from the proof of coverage. -/
namespace Hex.Honey.Grow
open Finset Frontier
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 9000000

def register6 : List (ℕ × ℕ) :=
  [(512,11),(832,10),(1024,17),(1152,6),(1472,2),(1552,2),
   (1664,10),(1760,2),(1920,3),(2048,6),(2080,125)]

def lowShelf := bank6.filter fun r => decide (Poly.total r.poly<2080)
def earlySix := lowShelf++bankSlim

def slimPoly : Poly := [0,0,0,0,0,0,166,526,728,504,146,10]
def nextLong : Poly := [0,0,0,0,0,0,188,412,228,4]
def nextShort : Poly := [0,0,0,0,0,0,384,448]

theorem slim_values : bankSlim.all (fun r => decide (r.poly=slimPoly))=true := by
  decide +kernel

theorem solo_misses : bank6.all (fun r => decide (Poly.total r.poly≠2080))=true := by
  decide +kernel

theorem low_valid : Witnesses lowShelf 6 69 :=
  bank6_ok.sub List.filter_sublist (by decide +kernel)

theorem early_valid (v : Witnesses bankSlim 6 125) : Witnesses earlySix 6 194 :=
  ⟨by rw [earlySix,List.length_append,low_valid.size,v.size],
    low_valid.each.add v.each,by decide +kernel⟩

theorem early_pairs : ((kinds earlySix).map (leads 6)).Nodup := by
  decide +kernel

theorem register_exact :
    (register6.map Prod.fst).Nodup ∧
    (register6.all fun r => decide ((slice earlySix r.1).length=r.2))=true ∧
    (earlySix.all fun r => decide (Poly.total r.poly ∈ register6.map Prod.fst))=true ∧
    (kinds earlySix).length=12 := by
  decide +kernel

theorem next_frequencies :
    let P := (slice earlySix 832).map Entry.poly
    (P.filter fun p => decide (p=nextLong)).length=9 ∧
    (P.filter fun p => decide (p=nextShort)).length=1 ∧
    (P.all fun p => decide (p=nextLong ∨ p=nextShort))=true := by
  decide +kernel

theorem solo_pairs : ((kinds bank6).map (leads 6)).Nodup ∧
    (kinds bank6).length=65 ∧ ((kinds bank6).map Poly.total).dedup.length=59 := by
  decide +kernel

end Hex.Honey.Grow
