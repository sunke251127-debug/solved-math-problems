import PairGraph
import PairRead
import MirrorWord

/-! Reconstruction on actual maximum independent sets, once the
two graphs have legal readings. -/
namespace Hex.Honey.Radial
open Finset Charge Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {L W : List ℕ} {n k d r i j : ℕ} {A B : Finset Pt}
local notation "Z" => (X : ℤ[X])
noncomputable section

def sameMoments (A B : Finset Pt) :=
  costSum A id=costSum B id ∧
  costSum A (fun j => j*(j-1))=costSum B (fun j => j*(j-1))

theorem spectrum_iff (k : ℕ) (x : W.length=n+1) (y : L.length=n+1)
    (u : W.sum≤3) (v : W.sum=L.sum) :
    readout k W=readout k L ↔ W=L ∨ W=L.reverse := by
  rw [readout_iff]
  constructor
  · intro e
    exact word_of_moments x y u v (congrArg slope e) (congrArg curve e)
  rintro (rfl|rfl)
  · rfl
  exact reverse_output _ (by omega)

theorem first_compare (D E : World) (x : W.length=n+1) (y : L.length=n+1)
    (u : W.sum≤3) (v : W.sum=L.sum) (a : frequency D.A=readout k W)
    (b : frequency E.A=readout k L) :
    costSum D.A id=costSum E.A id ↔ parallel n W L := by
  rw [parallel_fold n u (by omega),← slope_fold k x y u v,
    ← output_of_graph D a,← output_of_graph E b,slope_graph,slope_graph,Int.natCast_inj]

theorem both_compare (D E : World) (x : W.length=n+1) (y : L.length=n+1)
    (u : W.sum≤3) (v : W.sum=L.sum) (a : frequency D.A=readout k W)
    (b : frequency E.A=readout k L) :
    sameMoments D.A E.A ↔ frequency D.A=frequency E.A := by
  have z : sameMoments D.A E.A ↔ slope (output k W)=slope (output k L) ∧
      curve (output k W)=curve (output k L) := by
    rw [sameMoments,← output_of_graph D a,← output_of_graph E b,slope_graph,slope_graph,
      curve_graph,curve_graph,Int.natCast_inj,Int.natCast_inj]
  rw [z,a,b]
  constructor
  · rintro ⟨p,q⟩
    exact (spectrum_iff k x y u v).mpr (word_of_moments x y u v p q)
  intro e
  exact ⟨congrArg slope ((readout_iff k _ _).mp e),congrArg curve ((readout_iff k _ _).mp e)⟩

end
end Hex.Honey.Radial