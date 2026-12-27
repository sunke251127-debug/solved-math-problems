import Spread
import Junctions
import OuterEstimate

/-! A dichotomy for any reduced tree with switches of degree two and
even-port leaves. Negative incidences propagate over all its shared terminals. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i j : D.Area} {t : D.Gate} {c : Bool}

def red (t : D.Gate) := ∃ i ∈ D.adjacentAreas t, D.debit i t=2
def Thin := ∀ i, (D.joint i).card=1+(if i ∈ D.hubs then 1 else 0) ∧
  (D.figures i).q%2=0

theorem red_hub (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (h : i ∈ D.hubs) (m : t ∈ D.joint i)
    (p : D.red t) : D.debit i t=2 := by
  obtain ⟨j,a,b⟩ := p
  by_cases e : i=j
  · exact e.symm ▸ b
  have c := D.shared_switch hk l z h m
  unfold debit at *
  have f := (D.edge_weight hk l z a).2.2.2 (by omega)
  have := f.2.2 i (D.at_area.mpr (D.at_joint.mp m).1) e
  omega

theorem red_spreads (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (h : D.Thin)
    {u : D.Gate} (a : t ∈ D.joint i) (b : u ∈ D.joint j) (p : D.red t) :
    D.red u := by
  refine D.linked D.red ?_ a b p
  intro r x m y n v
  have d := (h r).1
  by_cases w : r ∈ D.hubs
  · rw [if_pos w] at d
    have := D.switch_cost hk l z d w m
    have := D.switch_cost hk l z d w n
    have := D.red_hub hk l z w m v
    exact ⟨r,D.at_area.mpr (D.at_joint.mp n).1,by omega⟩
  rw [if_neg w] at d
  exact (card_le_one.mp d.le _ m _ n) ▸ v

theorem demand_base (a : ℤ) :
    (∑ i : D.Area, if i ∈ D.hubs then a else 0)=(D.hubs.card:ℤ)*a := by
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]

theorem thin_dichotomy (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (h : D.Thin) :
    (2*D.hubs.card+1=Fintype.card D.Area ∧ ∀ i, ∀ t ∈ D.joint i, ¬D.red t) ∨
    (4*D.hubs.card+1 ≤ Fintype.card D.Area ∧ ∀ i, ∀ t ∈ D.joint i, D.red t) := by
  have d := D.total_demand hk l z
  have get (i) : (D.joint i).Nonempty := card_pos.mp (by have := (h i).1;omega)
  by_cases a : ∃ i, ∃ t ∈ D.joint i, D.red t
  · obtain ⟨i,t,m,b⟩ := a
    have e (j) (u) (g : u ∈ D.joint j) := D.red_spreads hk l z h m g b
    have v (j) : (if j ∈ D.hubs then (4:ℤ) else 0) ≤ D.demand j := by
      obtain ⟨f,p⟩ := h j
      obtain ⟨u,g⟩ := get j
      split
      next w =>
        rw [if_pos w] at f
        rw [D.switch_cost hk l z f w g,D.red_hub hk l z w g (e j u g)]
        decide
      next w =>
        rw [if_neg w] at f
        have := (D.leaf_cost hk l z f p g).2
        omega
    have y := sum_le_sum (s:=univ) fun j _ => v j
    rw [D.demand_base] at y
    exact .inr ⟨by omega,e⟩
  push Not at a
  have v (j) : (if j ∈ D.hubs then (2:ℤ) else 0)=D.demand j := by
    obtain ⟨f,p⟩ := h j
    obtain ⟨u,g⟩ := get j
    have b : D.debit j u ≠ 2 := fun r => a j u g ⟨j,D.at_area.mpr (D.at_joint.mp g).1,r⟩
    split
    next w =>
      rw [if_pos w] at f
      have := D.switch_cost hk l z f w g
      have := D.shared_switch hk l z w g
      omega
    next w =>
      rw [if_neg w] at f
      have := D.leaf_cost hk l z f p g
      omega
  have y := sum_congr (s₁:=univ) rfl fun j _ => v j
  rw [D.demand_base] at y
  change (D.hubs.card:ℤ)*2=∑ i,D.demand i at y
  exact .inl ⟨by omega,a⟩

theorem few_centres (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (n : 0 < D.centres) (u : k < 4*D.centres+5) :
    (D.centres=1 ∧ (k=6 ∨ k=8) ∨ D.centres=2 ∧ (k=10 ∨ k=12)) ∧
    D.Thin ∧ ∀ i, ∀ t ∈ D.joint i, D.red t := by
  obtain ⟨p,c,f,h⟩ := (D.outer_estimate hk l z n).2 u
  obtain ⟨_,_,v,_⟩ := D.extremal_forks hk l z n c f
  have e : D.Thin := by
    intro i
    have b := h i
    unfold Region.basic at b
    exact ⟨v i,by omega⟩
  rcases D.thin_dichotomy hk l z e with ⟨g,_⟩|⟨g,b⟩
  · omega
  exact ⟨by omega,e,b⟩

end Hex.Honey.World
