import Short
namespace Hex.Honey
open Finset
open scoped Classical
namespace Sector
variable {Y : Type} [Fintype Y] (Q : Sector Y) {i j : Y} {p : Pt}

theorem contact_total (h : Q.qnum+4*Q.data.D ≤ 12) : Q.x+2*Q.y=Q.qnum := by
  rw [← Q.counts.2]
  have t (i) : Q.len i=if i ∈ Q.near then 1 else 0 := by
    have := Q.all_short h i
    split
    next n => have := Q.tagged.mp n;omega
    next n => exact Nat.eq_zero_of_not_pos (mt Q.tagged.mpr n)
  simp_rw [t]
  rw [← sum_filter]
  simp [qnum]

theorem isolated (h : Q.qnum+4*Q.data.D ≤ 12) (m : p ∈ Q.A) (t : i ∈ Q.tags p)
    (d : I) (u : p+dir d ∈ Q.A) : skip (ringBits (Q.T.set i) p) d=true := by
  refine adj_free (Q.apart i) d u (fun v => Adj.ne (p:=p) ⟨d,rfl⟩ ?_)
  exact card_le_one.mp (Q.all_short h i) _ (Q.tag_eq.mpr ⟨m,t⟩) _ v

theorem triangle_left (h : Q.qnum+4*Q.data.D ≤ 12) (m : p ∈ Q.A) (g : I)
    (l : leafL p g ∈ Q.A) (r : leafR p g ∈ Q.A)
    (s : i ∈ Q.tags (leafL p g)) (t : j ∈ Q.tags (leafR p g)) : Q.hue i=Q.hue j := by
  have x : Fold (ringBits (Q.T.set i) (leafL p g)) g :=
    fold_of_skips ((Q.regular i).run l (Q.tag.mp s)).2.2
      (Q.isolated h l s _ (by rw [between_leaves];exact r))
      (Q.isolated h l s _ (by rw [leaf_backL];exact m))
  have y : Fold (ringBits (Q.T.set j) (leafR p g)) (g+2) :=
    fold_of_skips ((Q.regular j).run r (Q.tag.mp t)).2.2
      (Q.isolated h r t _ (by rw [step25,leaf_backR];exact m))
      (Q.isolated h r t _ (by rw [step20,between_other];exact l))
  rw [first_mark ((Q.regular i).pattern _ l) x,first_mark ((Q.regular j).pattern _ r) y,
     (show ∀ a : I, tint (a+2)=tint a by decide +kernel)]

theorem triple (h : Q.qnum+4*Q.data.D ≤ 12) (q : Q.qnum=3)
    (a : i ∈ Q.near) (b : j ∈ Q.near) : Q.hue i=Q.hue j := by
  have u := Q.contact_total h
  have g : Q.data.D + 7*Q.qnum=4*Q.x + 6*Q.y + 2*Q.z + 10 := Q.data.budget_eq
  have yz : Q.y=0 := by
    by_contra n
    have := Q.double_case n
    omega
  have y := Q.area
  have no : Q.z=0 := by omega
  have three : Q.A.card=3 := by omega
  have slim (p) (m : p ∈ Q.A) : Slim Q.A p := by
    have n : (Q.tags p).Nonempty := by
      by_contra! e
      have r := (Q.at_layer (n:=0)).mpr ⟨m,by rw [e,card_empty]⟩
      exact notMem_empty _ (card_eq_zero.mp no ▸ r)
    obtain ⟨z,w⟩ := n
    exact (Q.regular z).slim (Q.tag_eq.mpr ⟨m,w⟩)
      (le_antisymm (Q.all_short h z) (Q.tagged.mp (Q.incident m w)))
  have close (p) (m : p ∈ Q.A) (x) (n : x ∈ Q.A) (r : x ≠ p) : Adj p x := by
    obtain ⟨v,t,_,e⟩ := (Q.flat.linked.short_path m (mem_singleton_self p)
      (fun z k _ => slim z k) _ n).resolve_left (fun w => r (mem_singleton.mp w))
    rwa [mem_singleton.mp t] at e
  obtain ⟨x,m,mx⟩ := Q.chosen a
  obtain ⟨z,n,nz⟩ := Q.chosen b
  by_cases xz : x=z
  · subst z
    rw [card_le_one.mp (Q.none_double yz m) _ mx _ nz]
  have r : ({x,z} : Finset Pt).card < Q.A.card := by simp [three,xz]
  obtain ⟨p,pm,out⟩ := not_subset.mp (fun s : Q.A ⊆ {x,z} => (not_le.mpr r) (card_le_card s))
  simp only [mem_insert,mem_singleton,not_or] at out
  have ad := close x m z n (Ne.symm xz)
  obtain ⟨d,rfl⟩ := close p pm x m (Ne.symm out.1)
  obtain ⟨e,rfl⟩ := close p pm z n (Ne.symm out.2)
  have rep (d e : I) (t : d+1=e) : ∃ w : I, d=w+1 ∧ e=w+2 :=
    ⟨d-1,(show ∀ a : I, a=a-1+1 by decide +kernel) _,
      t.symm.trans ((show ∀ a : I, a+1=a-1+2 by decide +kernel) _)⟩
  rcases (adjacent_dir ..).mp ad with v|v
  · obtain ⟨w,rfl,rfl⟩ := rep _ _ v
    exact Q.triangle_left h pm w m n mx nz
  · obtain ⟨w,rfl,rfl⟩ := rep _ _ v
    exact (Q.triangle_left h pm w n m nz mx).symm
end Sector

namespace World
variable (D : World) {k : ℕ}

theorem port_each (c : Bool) (i : D.Area) : ∃ t ∈ (D.sector i).near, t.val ∈ D.starts c := by
  obtain ⟨v,mv⟩ := some_vertex (D.area_flat i).non
  have h : (D.ports c i).Nonempty := by
    rcases D.site_split c (D.atVertex (i:=i) mv) with m|m|m
    · obtain ⟨x,u,_⟩ := D.local_source c (Or.inl m)
      exact ⟨x,u⟩
    · exact ⟨_,m⟩
    · obtain ⟨x,u,_⟩ := D.local_source c (Or.inr m)
      exact ⟨x,u⟩
  obtain ⟨x,u⟩ := h
  obtain ⟨z,a⟩ := D.atPort.mp u
  let t : D.Gate := ⟨x,D.inTops.mpr (D.in_gate a)⟩
  exact ⟨t,(D.near i t).mp z,a⟩

theorem no_triangle (s : D.Separated) (i : D.Area)
    (b : (D.figures i).q+4*(D.figures i).D ≤ 12) : (D.figures i).q ≠ 3 := by
  intro t
  obtain ⟨x,u,h⟩ := D.port_each true i
  obtain ⟨y,w,g⟩ := D.port_each false i
  have e : D.hue x.val=D.hue y.val := (D.sector i).triple b t u w
  exact (show true ≠ false by decide) (((D.side_eq s (D.gate x)).mp h).symm.trans
    (e.trans ((D.side_eq s (D.gate y)).mp g)))
end World
end Hex.Honey
