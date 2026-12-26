import SumGaps
/-! Up to r exceptional regions for a minimizer, even when counting
weight patterns rather than just unweighted shapes. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {b x y : D.Block} {f g : D.Block → Bool} {c : Bool} {k : ℕ}

def StandardHub (i : D.Area) :=
  i ∈ D.hubs ∧ ∀ c, ∃ u v, u ≠ v ∧ D.ports c i={u,v} ∧
    ¬D.Alone i u ∧ D.weight c i u=0 ∧ D.Alone i v ∧ D.weight c i v=1

def StandardSix (i : D.Area) :=
  (D.figures i).q=6 ∧ (D.figures i).D=0 ∧
    ∀ c, (D.ports c i).card=3 ∧ ∀ b ∈ D.ports c i, D.weight c i b=1

theorem hub_gap [Nonempty D.Area] (a : D.Separated) (l : Lower (OrderStates D.le) k)
    (n : 4 < Fintype.card D.Gate) (s : (D.starts true).card=k)
    (t : (D.starts false).card=k) (h : i ∈ D.hubs) :
    0 ≤ D.gap i ∧ (D.gap i=0 → D.StandardHub i) := by
  obtain ⟨q,d⟩ := D.atHub.mp h
  have p : (D.figures i).q+4*(D.figures i).D ≤ 12 := by omega
  have eq : D.gap i=1-D.target i := by unfold gap; omega
  constructor
  · obtain ⟨u,_,v,_,e,_,x,y⟩ := D.shared_hub a l n s t h true
    have w := D.weight_bound a l s t p
      (show v ∈ D.ports true i by rw [e];simp)
    omega
  intro zero
  refine ⟨h,fun c => ?_⟩
  obtain ⟨u,_,v,r,e,b,x,y⟩ := D.shared_hub a l n s t h c
  have m : v ∈ D.ports c i := by rw [e];simp
  have w := D.weight_bound a l s t p m
  have al : D.Alone i v := by
    by_contra vn
    have := D.hub_weight a l s t m vn h
    omega
  exact ⟨u,v,r,e,b,by omega,al,by omega⟩

theorem gap_rule (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (i : D.Area) :
    0 ≤ D.gap i ∧ (0 < (D.figures i).D → 2 ≤ D.gap i) ∧
      (D.gap i=0 → D.StandardHub i ∨ D.StandardSix i) := by
  have two : 2 ≤ k := by omega
  letI := D.area_non two l
  have a := D.separated two l
  obtain ⟨n,s,t⟩ := D.side_totals hk l z
  by_cases h : i ∈ D.hubs
  · have d := (D.atHub.mp h).2
    obtain ⟨x,y⟩ := D.hub_gap a l (by omega) s t h
    exact ⟨x,by omega,fun p => Or.inl (y p)⟩
  obtain ⟨_,list,small⟩ := D.outer_region two l z i
  have m (c) := D.target_bound a l s t small c
  have b (c) : (D.figures i).q=(D.ports c i).card+(D.ports (!c) i).card :=
    D.ports_count a i c
  have price : 2*D.target i ≤ (D.figures i).q := by
    have := b true
    have := (m true).1
    have := (m (!true)).1
    omega
  rw [D.atHub] at h
  unfold Region.listed at list
  have e : D.gap i=((D.figures i).q:ℤ)+2*((D.figures i).D:ℤ)-3-D.target i := rfl
  refine ⟨by omega,by omega,fun v => Or.inr ⟨by omega,by omega,?_⟩⟩
  intro c
  have := b c
  have := (m c).1
  have := (m (!c)).1
  exact ⟨by omega,(m c).2 (by omega)⟩

theorem normal_iff (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (i : D.Area) :
    D.gap i=0 ↔ D.StandardHub i ∨ D.StandardSix i := by
  refine ⟨(D.gap_rule hk l z i).2.2,?_⟩
  rintro (⟨a,b⟩|⟨q,d,h⟩)
  · obtain ⟨u,v,n,e,_,x,_,y⟩ := b true
    obtain ⟨q,d⟩ := D.atHub.mp a
    rw [gap,target,e,sum_pair n,x,y,q,d]
    decide
  · obtain ⟨a,b⟩ := h true
    have t : D.target i=3 := by
      unfold target
      rw [sum_congr rfl b,sum_const,a]
      decide
    rw [gap,t,q,d]
    decide

end Hex.Honey.World
