import Outside

/-! Simple boundary means that the graph carried by the exterior edges
is nonempty, connected and 2-regular. The definition requires neither
connected cells nor any Euler or exterior-walk hypothesis. -/
namespace Hex.Honey
open Finset
variable {A D : Finset Pt} {E F : Finset Seg} {v : V} {e : Seg}

def endpoints (E : Finset Seg) := E.biUnion (fun e => {net.left e,net.right e})

theorem mem_endpoints : v ∈ endpoints E ↔ ∃ e ∈ E, net.hit v e := by
  simp only [endpoints,mem_biUnion,mem_insert,mem_singleton,Net.hit]
  grind

theorem positive_degree : 0 < net.degree E v ↔ v ∈ endpoints E := by
  rw [Net.degree,card_pos,mem_endpoints,Finset.Nonempty]
  simp only [mem_filter]

theorem incident_left (m : e ∈ E) : net.left e ∈ endpoints E :=
  mem_endpoints.mpr ⟨e,m,.inl rfl⟩

theorem incident_right (m : e ∈ E) : net.right e ∈ endpoints E :=
  mem_endpoints.mpr ⟨e,m,.inr rfl⟩

theorem rim_degree (A : Finset Pt) (v : V) (m : v ∈ endpoints (rim A)) :
    net.degree (rim A) v=2 := by
  have h := positive_degree.mpr m
  have t := even_rim A v
  have y : net.degree (rim A) v ≤ net.degree (edges A) v :=
    card_le_card (filter_subset_filter _ (rim_sub A))
  have := degree_at_most A v
  omega

def Circuit (E : Finset Seg) : Prop :=
  E.Nonempty ∧ ∀ F ⊆ E, F.Nonempty → (∀ v, net.degree F v % 2=0) → F=E

def SimpleBoundary (A : Finset Pt) : Prop :=
  (rim A).Nonempty ∧ net.Connects (endpoints (rim A)) (rim A) ∧
    ∀ v ∈ endpoints (rim A), net.degree (rim A) v=2

theorem Flat.circuit (a : Flat A) : Circuit (rim A) := by
  refine ⟨rim_nonempty a.non,?_⟩
  intro F sub n even
  obtain ⟨v,hv⟩ := some_vertex a.non
  obtain ⟨L,s,rfl⟩ := a.fill _ hv (Net.mem_cycles.mpr
    ⟨sub.trans (rim_sub A),fun x _ _ => even x⟩)
  have t : L.Nonempty := by
    by_contra! h
    rw [h,rim_empty] at n
    exact not_nonempty_empty n
  obtain ⟨p,m⟩ := t
  have h : A ⊆ L := by
    intro q u
    refine a.linked (· ∈ L) ?_ p (s m) m q u
    rintro x hx _ hy ⟨i,rfl⟩ k
    by_contra y
    have bad := (side_rim A x i).mp (sub ((side_rim L x i).mpr (.inl ⟨k,y⟩)))
    exact bad.elim (fun z => z.2 hy) (fun z => z.2 hx)
  rw [Subset.antisymm s h]

theorem Circuit.connected (g : Circuit (rim A)) :
    net.Connects (endpoints (rim A)) (rim A) := by
  classical
  intro P h x hx px y hy
  let F := (rim A).filter (fun e => P (net.left e))
  have same (v : V) (e : Seg) (m : e ∈ rim A) (u : net.hit v e) :
      P (net.left e) ↔ P v :=
    u.elim (fun q => q ▸ Iff.rfl) (fun q => q ▸ h e m)
  have even (v : V) : net.degree F v % 2=0 := by
    by_cases pv : P v
    · have eq : F.filter (net.hit v)=(rim A).filter (net.hit v) := by
        ext e
        simp only [F,mem_filter]
        exact ⟨fun k => ⟨k.1.1,k.2⟩,fun k => ⟨⟨k.1,(same _ _ k.1 k.2).mpr pv⟩,k.2⟩⟩
      rw [Net.degree,eq]
      exact even_rim _ _
    · have eq : F.filter (net.hit v)=∅ := by
        apply eq_empty_of_forall_notMem
        intro e m
        obtain ⟨s,t⟩ := mem_filter.mp m
        obtain ⟨u,w⟩ := mem_filter.mp s
        exact pv ((same _ _ u t).mp w)
      rw [Net.degree,eq,card_empty]
  obtain ⟨e,u,w⟩ := mem_endpoints.mp hx
  have n : F.Nonempty := ⟨e,mem_filter.mpr ⟨u,(same _ _ u w).mpr px⟩⟩
  have eq : F = rim A := g.2 F (filter_subset ..) n even
  obtain ⟨d,m,t⟩ := mem_endpoints.mp hy
  have fd : d ∈ F := eq.symm ▸ m
  exact (same _ _ m t).mp (mem_filter.mp fd).2

theorem SimpleBoundary.circuit (a : SimpleBoundary A) : Circuit (rim A) := by
  refine ⟨a.1,?_⟩
  intro F sub n even
  have all (v : V) (m : v ∈ endpoints F) (e : Seg) (h : e ∈ rim A) (t : net.hit v e) :
      e ∈ F := by
    have big := positive_degree.mpr m
    have l := even v
    have b := a.2.2 v (mem_endpoints.mpr ⟨e,h,t⟩)
    have eq : F.filter (net.hit v)=(rim A).filter (net.hit v) :=
      eq_of_subset_of_card_le (filter_subset_filter _ sub)
        (show net.degree (rim A) v ≤ net.degree F v by omega)
    have k : e ∈ F.filter (net.hit v) := eq.symm ▸ mem_filter.mpr ⟨h,t⟩
    exact (mem_filter.mp k).1
  have move (e : Seg) (m : e ∈ rim A) :
      net.left e ∈ endpoints F ↔ net.right e ∈ endpoints F :=
    ⟨fun h => incident_right (all _ h _ m (.inl rfl)),
     fun h => incident_left (all _ h _ m (.inr rfl))⟩
  obtain ⟨d,u⟩ := n
  refine Subset.antisymm sub ?_
  intro e m
  exact all _ (a.2.1 _ move _ (incident_left (sub u)) (incident_left u) _ (incident_left m))
    e m (.inl rfl)

theorem Circuit.flat (a : Circuit (rim A)) : Flat A := by
  classical
  have n : A.Nonempty := by
    by_contra! e
    have := a.1
    rw [e,rim_empty] at this
    exact not_nonempty_empty this
  have m : Meets A := by
    intro P h x mx px y my
    let L := A.filter P
    have u : L.Nonempty := ⟨x,mem_filter.mpr ⟨mx,px⟩⟩
    have sub : rim L ⊆ rim A := by
      intro e b
      obtain ⟨p,mp,i,j,rfl⟩ := mem_rim.mp b
      obtain ⟨q,pq⟩ := mem_filter.mp mp
      exact mem_rim.mpr ⟨p,q,i,fun t =>
        j (mem_filter.mpr ⟨t,h p q _ t ⟨i,rfl⟩ pq⟩),rfl⟩
    have eq := rim_injective (a.2 _ sub (rim_nonempty u) (even_rim _))
    have ly : y ∈ L := eq.symm ▸ my
    exact (mem_filter.mp ly).2
  apply HoleFree.flat _ n m
  intro p np D
  by_contra! h
  let L := D.filter (OutsideWalk A p)
  have ok (q : Pt) (t : OutsideWalk A p q) : q ∈ L :=
    mem_filter.mpr ⟨by by_contra j;exact h q j t,t⟩
  have sub : rim L ⊆ rim A := by
    intro e t
    obtain ⟨x,u,i,j,rfl⟩ := mem_rim.mp t
    have w := (mem_filter.mp u).2
    exact (side_rim A x i).mpr (.inr ⟨by
      by_contra g
      exact j (ok _ (.step w ⟨i,rfl⟩ g)),w.absent⟩)
  have mp := ok p (.start np)
  have eq := rim_injective (a.2 _ sub (rim_nonempty ⟨_,mp⟩) (even_rim _))
  exact np (eq ▸ mp)

theorem flat_iff_simple : Flat A ↔ SimpleBoundary A :=
  ⟨fun h => ⟨h.circuit.1,h.circuit.connected,rim_degree A⟩,fun h => h.circuit.flat⟩
end Hex.Honey
