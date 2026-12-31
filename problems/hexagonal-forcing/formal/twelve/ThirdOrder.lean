import ThirdAreas
import NonaBlock

/-! Threefold symmetry forces a congruence on the forcing number
itself. The two divisibilities come from the terminal count and
the number of incidences in the decomposition tree. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {D : World} {k : ℕ} {A : Finset Pt}

theorem World.ThirdTurn.divisibility (p : D.ThirdTurn) (hk : 3≤k) (a : Optimal D.A k) :
    3 ∣ k ∧ 3 ∣ (k-3)/4 := by
  have h := p.gate_action.card_three (X:=univ) (fun _ _ => mem_univ _)
    (fun t _ => p.free_terminals hk a t)
  have r := p.area_action.sum_three (X:=univ) (fun i => (D.figures i).q)
    (fun _ _ => mem_univ _) (fun i _ => p.port_size i)
    (fun _ _ b => p.fixed_ports hk a b)
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have e := (D.side_totals hk l (D.clean_min a.2.2.1 a.2.2.2).2.1).1
  have y := D.area_count_flat hk a (p.no_defect hk a)
  have z := D.total_ends
  rw [card_univ] at h
  obtain ⟨x,hx⟩ := h
  obtain ⟨y',hy⟩ := r
  change (∑ i, (D.figures i).q)=3*y' at hy
  exact ⟨⟨x/2,by omega⟩,⟨(y'-x)/2,by omega⟩⟩

theorem threefold_residue (hk : 3≤k) (a : Optimal A k) (t : Threefold A) :
    k%12=3 ∨ k%12=6 := by
  obtain ⟨M,m⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
  obtain ⟨g,u,e⟩ := t
  let p : D.ThirdTurn := ⟨g,u,by rw [funext g.action];exact e⟩
  obtain ⟨d,f⟩ := p.divisibility hk a
  omega

theorem threefold_no_triples (hk : 3≤k) (a : Optimal A k) (t : Threefold A) :
    ¬HasTriple A := by
  rintro ⟨D,rfl,i,b⟩
  obtain ⟨g,u,e⟩ := t
  let p : D.ThirdTurn := ⟨g,u,by rw [funext g.action];exact e⟩
  rw [p.no_triples hk a] at b
  contradiction

end Hex.Honey
