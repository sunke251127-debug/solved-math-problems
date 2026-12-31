import PollenCensus
import PollenCheck0
import PollenCheck1
import PollenCheck2
import PollenCheck3
import PollenCheck4
import PollenCheck5
import PollenCheck6

/-! Complete order-ten depth and average frontiers. Rows zero to three recover the five ternary classes. Rows four to seven recover the entire weighted tree. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Sections.Policy.Pollen
open Plan
variable {a : Survey} {i j k v n d m s h e u q : ℕ} {f : ℕ → Plan} {S : Finset ℕ} {t : Plan}

open Grow Grow.Saddle.Gauge

variable {r : Fin n → Finset Pt}

theorem census4 (g : Represents (fun A => Optimal A 10) r) :
    Window r (Identifies Round0.hidden) Round0.hidden
      5 8184212 8151860 8151860 [2,20,24,29,33,37,42,46,51,55,59,64,68] 64 :=
  Round0.final_cost.window Round0.launch verified_shapes rfl
    (fun _ => reads_tree) g

theorem depth4 : BestDepth Round0.rates Round0.hidden 8151860 6 :=
  Round0.final_cost.one_later (by decide)

theorem census5 (g : Represents (fun A => Optimal A 10) r) :
    Window r (Identifies Round1.hidden) Round1.hidden
      5 8965188 8619831 8619831 [24,37,64] 64 :=
  Round1.final_cost.window Round1.launch verified_shapes rfl
    (fun _ => reads_tree) g

theorem depth5 : BestDepth Round1.rates Round1.hidden 8619831 6 :=
  Round1.final_cost.one_later (by decide)

theorem census6 (g : Represents (fun A => Optimal A 10) r) :
    Window r (Identifies Round2.hidden) Round2.hidden
      5 8189824 8162447 8162447 [2,24,29,33,37,42,51,64,68] 64 :=
  Round2.final_cost.window Round2.launch verified_shapes rfl
    (fun _ => reads_tree) g

theorem depth6 : BestDepth Round2.rates Round2.hidden 8162447 6 :=
  Round2.final_cost.one_later (by decide)

theorem census7 (g : Represents (fun A => Optimal A 10) r) :
    Window r (Identifies Round3.hidden) Round3.hidden
      5 9002995 8635942 8632644 [24,37,64] 64 :=
  Round3.final_cost.window Round3.launch verified_shapes rfl
    (fun _ => reads_tree) g

theorem depth7 : BestDepth Round3.rates Round3.hidden 8632644 7 :=
  Round3.final_cost.two_later (by decide) (by decide)

theorem census0 (g : Represents (fun A => Optimal A 10) r) :
    Window r (ReadsProfile Round4.hidden) Round4.hidden
      3 3922176 3618757 3618757 [37,42,51,59,81] 37 :=
  Round4.final_cost.window Round4.launch verified_shapes rfl
    (fun _ => reads rfl) g

theorem depth0 : BestDepth Round4.rates Round4.hidden 3618757 4 :=
  Round4.final_cost.one_later (by decide)

theorem census1 (g : Represents (fun A => Optimal A 10) r) :
    Window r (ReadsProfile Round4.fewer) Round4.fewer
      3 3922176 3618757 3618757 [37,42,51,59,81] 37 :=
  Round4.without_two.window Round4.launchReduced verified_shapes rfl
    (fun _ => reads rfl) g

theorem depth1 : BestDepth Round4.rates Round4.fewer 3618757 4 :=
  Round4.without_two.one_later (by decide)

theorem census2 (g : Represents (fun A => Optimal A 10) r) :
    Window r (ReadsProfile Round5.hidden) Round5.hidden
      3 3922176 3810517 3810517 [37,42,51] 37 :=
  Round5.final_cost.window Round5.launch verified_shapes rfl
    (fun _ => reads rfl) g

theorem depth2 : BestDepth Round5.rates Round5.hidden 3810517 4 :=
  Round5.final_cost.one_later (by decide)

theorem census3 (g : Represents (fun A => Optimal A 10) r) :
    Window r (ReadsProfile Round5.fewer) Round5.fewer
      3 3922176 3810517 3810517 [37,42,51] 37 :=
  Round5.without_two.window Round5.launchReduced verified_shapes rfl
    (fun _ => reads rfl) g

theorem depth3 : BestDepth Round5.rates Round5.fewer 3810517 4 :=
  Round5.without_two.one_later (by decide)

theorem uniform_start (t : Plan) (a : ReadsProfile [] t) :
    68≤bill Round6.rates [] t ∧ (bill Round6.rates [] t=68 → t.first=some 51) :=
  Round6.final_cost.lower_unrestricted t
    ((reads (p:=Round6.rates) rfl).mpr a)

theorem tree_uniform : Feasible Round6.rates [] 3 68 :=
  (Round6.final_cost.exact_cost 3 68).mpr (by decide)

end Books.Sections.Policy.Pollen
end Hex.Honey
