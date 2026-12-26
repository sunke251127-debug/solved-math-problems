import Balance

/-! Every source and sink is the full graph carried by a nonempty disk
of cells. Both containments of edge and vertex sets are proved. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {A L : Finset Pt} {b : D.Block} {e : Seg} {v : V}

theorem room_sub (b : D.Block) : D.room b ⊆ D.A := filter_subset ..
theorem room_verts (b : D.Block) : verts (D.room b) ⊆ b.val := by
  intro v m
  obtain ⟨p,g,a⟩ := mem_verts.mp m
  exact (D.inRoom.mp g).2 a

theorem room_edges (b : D.Block) : edges (D.room b) ⊆ D.inside b := by
  intro e m
  obtain ⟨l,r⟩ := edges_ends m
  exact D.inInside.mpr ⟨edges_mono (D.room_sub b) m,
    (D.labelled.mp (D.room_verts _ l)).2,(D.labelled.mp (D.room_verts _ r)).2⟩

theorem enclosed (t : D.Ends b) (s : L ⊆ D.A) (h : rim L ⊆ D.inside b) :
    L ⊆ D.room b :=
  fun p m => D.inRoom.mpr ⟨s m,fun _ g => D.trapped t s h (mem_verts.mpr ⟨p,m,g⟩)⟩

theorem end_edges (t : D.Ends b) : edges (D.room b)=D.inside b := by
  refine Subset.antisymm (D.room_edges b) (fun e h => ?_)
  obtain ⟨L,s,m,g⟩ := D.on_rim t h
  exact edges_mono (D.enclosed t s m) (rim_sub L g)

theorem end_verts (t : D.Ends b) : verts (D.room b)=b.val := by
  refine Subset.antisymm (D.room_verts b) (fun v h => ?_)
  obtain ⟨e,m,g⟩ := D.incident h
  rw [v_iff,D.end_edges t]
  exact ⟨e,m,g⟩

theorem end_complex (b : D.Block) :
    net.Complex b.val (D.inside b) (D.room b) rim :=
  ⟨D.good b,D.block_non b,rim_injective,fun L s =>
    (rim_sub L).trans ((edges_mono s).trans (D.room_edges b)),fun _ _ => even_rim _⟩

theorem end_non (t : D.Ends b) : (D.room b).Nonempty := by
  have m := D.rep_in b
  rw [← D.end_verts t,mem_verts] at m
  obtain ⟨p,h,_⟩ := m
  exact ⟨p,h⟩

theorem end_flat (t : D.Ends b) : Flat (D.room b) := by
  refine ⟨D.end_non t,cont_meets ?_,?_⟩
  · rw [D.end_verts t,D.end_edges t]
    exact (D.good b).conn
  rw [D.end_verts t,D.end_edges t]
  apply ((D.end_complex b).exact_iff (D.rep_in b)).mpr
  intro X m
  obtain ⟨L,n,rfl⟩ := D.flat.fill _ (D.rep_active b) (Net.lift_cycle (D.good b) (D.insub b) m)
  exact ⟨L,D.enclosed t n (Net.mem_cycles.mp m).1,rfl⟩

theorem end_two (t : D.Ends b) (h : v ∈ b.val) : 2 ≤ net.degree (D.inside b) v := by
  rw [← D.end_edges t]
  exact degree_at_least ((D.end_verts t).symm ▸ h)

theorem end_near (t : D.Ends b) (m : v ∈ b.val)
    {p : Pt} (c : v ∈ corners p) (n : p ∉ D.room b) :
    ∃ q ∈ D.room b, Adj p q ∧ v ∈ corners q := by
  rw [← D.end_verts t,mem_verts] at m
  obtain ⟨q,h,g⟩ := m
  exact ⟨q,h,(share_corner c g).resolve_left (fun z => n (z.symm ▸ h)),g⟩
end Hex.Honey.World
