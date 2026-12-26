import RootSwitch
/-! Quantitative strengthening using an arbitrary region as root. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {b x y : D.Block} {f g : D.Block → Bool} {c : Bool} {k : ℕ}

theorem mark_gain (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k) (o : D.Area) :
    2*D.hubs.card+1+4*k ≤ Fintype.card D.Area+2*Fintype.card D.Gate+
      (if o ∈ D.hubs then 1 else 0) := by
  have a : 2 ≤ k := by omega
  letI := D.area_non a l
  have s := D.separated a l
  have h : 4 < Fintype.card D.Gate := by have := D.gates_lower a l;omega
  let W := D.boards s h
  obtain ⟨d,x,p⟩ := D.split.prefer_root D.hubs o
  have m := D.total_ends
  simp_rw [D.ports_count s _ true] at m
  rw [sum_add_distrib,D.gate_card s true] at m
  rw [D.gate_card s true]
  refine W.ranked k l m o d x ?_
  intro i hi n
  obtain ⟨v,t,j,u,r⟩ := p i hi n
  have b := (D.near i v).mpr t
  have y := (D.near j v).mpr u
  have z := mem_union.mp ((Finset.ext_iff.mp (D.both true) v.val).mpr v.property)
  exact ⟨j,r,z.imp
    (fun g => ⟨_,D.atPort.mpr ⟨b,g⟩,D.atPort.mpr ⟨y,g⟩⟩)
    (fun g => ⟨_,D.atPort.mpr ⟨b,g⟩,D.atPort.mpr ⟨y,g⟩⟩)⟩

noncomputable def darkAreas := univ.filter (fun i => 0 < D.innerArea i)

theorem root_stability (n : 3 ≤ k) (lo : Lower (OrderStates D.le) k) (o : D.Area) :
    70*k+33*(Fintype.card D.Gate-2*k)+8*D.centres+8*D.darkAreas.card ≤
      8*D.A.card+34+(if o ∈ D.hubs then 1 else 0) := by
  have r : 2 ≤ k := by omega
  letI := D.area_non r lo
  have s := D.separated r lo
  have b := D.gates_lower r lo
  have h : 4 < Fintype.card D.Gate := by omega
  let P := D.certificate s h
  have f : 2*D.A.card+9+Fintype.card D.Area=9*Fintype.card D.Gate+
      (∑ i,(D.figures i).D)+2*(∑ t,D.capSum t) := by
    rw [← D.explicit_area s h]
    exact P.accounting
  have g : (∑ i,P.slack i)+6*Fintype.card D.Area=(∑ i,(D.figures i).q)+
      4*(∑ i,(D.figures i).D)+D.hubs.card*2 := P.slack_total
  have price (i) : 8*D.innerArea i+8*(if 0 < D.innerArea i then 1 else 0) ≤ P.slack i := by
    split
    next u =>
      have v : 2*D.innerArea i+3 ≤ (P.cells i).D :=
        (D.sector i).dark_gap (card_pos.mp u)
      have q : 2 ≤ (P.cells i).q := by
        obtain ⟨p,m,t⟩ := D.port_each true i
        obtain ⟨x,y,z⟩ := D.port_each false i
        exact one_lt_card.mpr ⟨p,m,x,y,fun e => D.not_both s t (e.symm ▸ z)⟩
      have := P.slack_exact i
      omega
    next => omega
  have j := sum_le_sum (s:=univ) (fun i _ => price i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← count_sum] at j
  change 8*(∑ i,D.innerArea i)+8*D.darkAreas.card ≤ _ at j
  have v := sum_le_sum (s:=univ) (fun t _ => D.inner_cap t)
  have e : D.centres ≤ (∑ i,D.innerArea i)+(∑ t,D.innerEnd t) := D.enclosed_count
  have := D.total_ends
  have := D.mark_gain n lo o
  omega

theorem strong_stability (n : 3 ≤ k) (lo : Lower (OrderStates D.le) k) :
    70*k+32*(Fintype.card D.Gate-2*k)+8*D.centres+8*D.darkAreas.card ≤
      8*D.A.card+34 ∧
    H k+4*(Fintype.card D.Gate-2*k)+D.centres+D.darkAreas.card ≤ D.A.card := by
  obtain ⟨o⟩ := D.area_non (by omega : 2 ≤ k) lo
  have g := D.root_stability n lo o
  have u := (main_result.2.2 k n).2.2.1
  split at g <;> omega

end Hex.Honey.World
