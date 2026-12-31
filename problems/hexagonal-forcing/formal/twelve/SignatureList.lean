import TypePeriod

/-! An executable list of the planar point groups. It contains a pair exactly when that rotation count and reflection flag occur together on an actual optimum. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

instance allowedInst (k r : ℕ) (b : Bool) : Decidable (Allowed k r b) := by
  unfold Allowed PairOrder
  infer_instance

def possibilities : Finset (ℕ × Bool) :=
  {(1,false),(1,true),(2,false),(2,true),(3,false),(3,true),(6,true)}

def spectrumSet (k : ℕ) :=
  possibilities.filter (fun p => Allowed k p.1 p.2)

theorem contained {r : ℕ} (u : Allowed k r b) : (r,b) ∈ possibilities := by
  rcases u with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,rfl,_⟩
  · cases b <;> decide
  · cases b <;> decide
  · cases b <;> decide
  decide

theorem listed (hk : 1≤k) (r : ℕ) (b : Bool) : (r,b) ∈ spectrumSet k ↔ Occurs k r b := by
  rw [spectrum hk,spectrumSet,mem_filter]
  exact ⟨fun h => h.2,fun u => ⟨contained u,u⟩⟩

theorem standard_order (m : 4≤k) : spectrumSet k=spectrumSet ((k-4)%48+4) := by
  let t := (k-4)%48+4
  have a : t≤k ∧ 4≤t ∧ 48 ∣ k-t := by unfold t; omega
  have h := period_of 4 (k-t) le_rfl a.2.2 t a.2.1
  rw [show t+(k-t)=k by omega] at h
  change spectrumSet k=spectrumSet t
  apply Finset.ext
  rintro ⟨r,b⟩
  rw [listed (by omega : 1≤k),listed (by omega : 1≤t)]
  exact h r b

end PointGroup

end Hex.Honey
