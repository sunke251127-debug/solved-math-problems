import SameTotal
import PathPayout
import ChainSpan

/-! Classification by the full forcing distribution at k=4n+3. -/
namespace Hex.Honey
open Finset Charge
open scoped Classical
variable {n : ℕ} {A B : Finset Pt}

theorem joint_frequencies (p : 0<n) (z : JointOptimal A (4*n+3)) (k : ℕ) :
    frequency A k=World.pathFrequency n k := by
  obtain ⟨M,m⟩ := z.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr z.1.1,m⟩
  exact D.path_frequency p z k

theorem joint_same (p : 0<n) (x : JointOptimal A (4*n+3)) (y : JointOptimal B (4*n+3)) :
    ∀ j, frequency A j=frequency B j := fun j =>
  (joint_frequencies p x j).trans (joint_frequencies p y j).symm

theorem joint_law (p : 0<n) (x : JointOptimal A (4*n+3)) : ClosedLaw A 0 n := by
  obtain ⟨B,_,y,w⟩ := straight_count (r:=0) (by decide) n
  rw [show 3+0+4*n=4*n+3 by omega] at y
  have z : JointOptimal B (4*n+3) := ⟨y,w.mass.trans (J_regular p).symm⟩
  exact ⟨x.2.trans (J_regular p),fun j => (joint_same p x z j).trans (w.bins j)⟩

theorem joint_bins_iff (p : 0<n) (y : Optimal A (4*n+3)) :
    JointOptimal A (4*n+3) ↔ ∀ j, frequency A j=(full 0 n Polynomial.X).coeff j := by
  refine ⟨fun x => (joint_law p x).bins,fun e => ?_⟩
  obtain ⟨B,v,g⟩ := J_spec (k:=4*n+3) (by omega)
  have h := joint_law (A:=B) p ⟨v,g⟩
  obtain ⟨M,m⟩ := y.2.1
  obtain ⟨N,b⟩ := v.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr y.1,m⟩
  let E : World := ⟨B,N,flat_iff_holeFree.mpr v.1,b⟩
  exact ⟨y,(match_mass D E (fun j => (e j).trans (h.bins j).symm)).trans g⟩

theorem joint_interval (p : 0<n) (x : JointOptimal A (4*n+3)) :
    frequency A (4*n+3)=least 0 n ∧ frequency A (9*n+6)=2*4^n ∧
    ∀ j, 0 < frequency A j ↔ 4*n+3 ≤ j ∧ j ≤ 9*n+6 := by
  have t := joint_law p x
  have h : 3+0+4*n+(3+5*n)=9*n+6 := by omega
  have l : 3+0+4*n=4*n+3 := by omega
  refine ⟨l ▸ t.counts.2,h ▸ t.top,fun j => ?_⟩
  rw [t.support,h,l]

end Hex.Honey
