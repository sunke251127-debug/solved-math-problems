import FibreCounts
import TinyT

/-! Orders below seven. In the only two-spectrum case the first
moments are 648 and 576. -/
namespace Hex.Honey.Radial
open Finset Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {W L : List ℕ} {n m r i j k : ℕ} {A B : Finset Pt}

open Grow Polynomial

theorem graph_moments (a : JointOptimal A k) (b : JointOptimal B k)
    (h : frequency A=frequency B) : sameMoments A B := by
  obtain ⟨M,p⟩ := a.1.2.1
  obtain ⟨N,q⟩ := b.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1.1,p⟩
  let E : World := ⟨B,N,flat_iff_holeFree.mpr b.1.1,q⟩
  have z : forcingSum D.A (X:ℕ[X])=forcingSum E.A (X:ℕ[X]) := by
    ext i
    rw [sum_coeff D,sum_coeff E]
    exact congrFun h i
  let f := mapRingHom (Nat.castRingHom ℤ)
  have y := congrArg f z
  rw [map_forcingSum,map_forcingSum,show f X=(X:ℤ[X]) by simp [f]] at y
  have v := congrArg slope y
  have w := congrArg curve y
  rw [slope_graph,slope_graph,Int.natCast_inj] at v
  rw [curve_graph,curve_graph,Int.natCast_inj] at w
  exact ⟨v,w⟩

theorem graph_cost {p : Frontier.Poly} (a : JointOptimal A k)
    (x : ∀ i, frequency A i=Frontier.Poly.atD p i) : costSum A id=evalBins id p := by
  obtain ⟨M,m⟩ := a.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1.1,m⟩
  exact cost_sum_of D.coding x id

theorem four_cases (a : JointOptimal A 4) :
    (frequency A=frequency best4_0.toFinset ∧ costSum A id=648) ∨
    (frequency A=frequency best4_3.toFinset ∧ costSum A id=576) := by
  have x : frequency A ∈ jointSpectra 4 := ⟨A,a,rfl⟩
  rw [four_spectra,Set.mem_insert_iff,Set.mem_singleton_iff] at x
  rcases x with q|q
  · exact Or.inl ⟨q,(graph_cost a (fun i => (congrFun q i).trans
      (best4_0_checked.bins i))).trans (by decide +kernel)⟩
  exact Or.inr ⟨q,(graph_cost a (fun i => (congrFun q i).trans
    (best4_3_checked.bins i))).trans (by decide +kernel)⟩

theorem four_injective (a : JointOptimal A 4) (b : JointOptimal B 4)
    (h : costSum A id=costSum B id) : frequency A=frequency B := by
  rcases four_cases a with ⟨p,x⟩|⟨p,x⟩ <;> rcases four_cases b with ⟨q,y⟩|⟨q,y⟩
  · exact p.trans q.symm
  · omega
  · omega
  exact p.trans q.symm

theorem injective_small (v : T 6=1) (t : 1≤k) (u : k≤6)
    (a : JointOptimal A k) (b : JointOptimal B k) (h : costSum A id=costSum B id) :
    frequency A=frequency B := by
  by_cases q : k=4
  · subst k;exact four_injective a b h
  obtain ⟨v1,v2,v3,_,v5⟩ := T_initial
  have p : T k=1 := by
    rcases show k=1 ∨ k=2 ∨ k=3 ∨ k=5 ∨ k=6 by omega with rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨z,y⟩ := Set.ncard_eq_one.mp p
  have f : frequency A ∈ jointSpectra k := ⟨A,a,rfl⟩
  have g : frequency B ∈ jointSpectra k := ⟨B,b,rfl⟩
  rw [y,Set.mem_singleton_iff] at f g
  exact f.trans g.symm

end Hex.Honey.Radial