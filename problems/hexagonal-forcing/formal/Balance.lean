import NoBridge
import Loads

namespace Hex.Honey
open Finset
variable {A L : Finset Pt} {v : V} {e : Seg}

theorem saturate (a : v ∈ verts L) (h : ∀ e ∈ rim L, ¬ net.hit v e) :
    starV L v=3 ∧ (∀ e ∈ edges A, net.hit v e → e ∈ edges L) := by
  obtain ⟨p,m,c⟩ := mem_verts.mp a
  obtain ⟨i,rfl⟩ := mem_corners.mp c
  have near (j : I) (b : side p j ∈ fork p i) : p+dir j ∈ L := by
    by_contra n
    exact h _ ((side_rim ..).mpr (.inl ⟨m,n⟩)) (fork_hits b)
  have u := near i (by simp [fork])
  have w := near (i+1) (by simp [fork])
  refine ⟨(star_full m i).mpr ⟨u,w⟩,?_⟩
  intro d a b
  have t := star_edges a b
  simp only [fork,mem_insert,mem_singleton] at t
  rcases t with rfl|rfl|rfl
  · exact has_edge m _
  · exact has_edge m _
  · exact (third_mem ..).mpr (.inl u)

namespace World
open scoped Classical
variable (D : World) {b : D.Block} {S : Finset V}
theorem single (h : v ∈ D.U) : net.degree D.pairs v = 1 := by
  obtain ⟨e,a,i⟩ := D.chosen h
  apply card_eq_one.mpr
  refine ⟨e,?_⟩
  ext d
  rw [mem_filter,D.inPairs,mem_singleton]
  exact ⟨fun z => D.chosen_unique z.1 a z.2 i,by rintro rfl;exact ⟨a,i⟩⟩

theorem mates (h : D.selectedEdge e) (b : D.Block) :
    net.left e ∈ b.val ↔ net.right e ∈ b.val := by
  have z := edges_ends (D.edge_sub h)
  rw [D.labelled,D.labelled,and_iff_right z.1,and_iff_right z.2,D.matched h]

theorem balanced (b : D.Block) : (colour b.val true).card=(colour b.val false).card :=
  colour_eq (E:=D.pairs) (fun _ he => D.mates (D.inPairs.mp he) b)
    (fun _ m => D.single (D.block_sub b m))

theorem close (sub : S ⊆ D.U) (full : ∀ v ∈ S, net.degree D.E v=3)
    (cover : ∀ e ∈ D.pairs, net.left e ∈ S ↔ net.right e ∈ S)
    (one : (∀ e ∈ D.E, net.left e ∈ S → net.right e ∈ S) ∨
           (∀ e ∈ D.E, net.right e ∈ S → net.left e ∈ S)) :
    ∀ e ∈ D.E, net.left e ∈ S ↔ net.right e ∈ S := by
  have t := colour_eq cover (fun _ m => D.single (sub m))
  have eq : (load D.E S true).card=(load D.E S false).card := by
    rw [load_regular full,load_regular full,t]
  have a : load D.E S true = load D.E S false := by
    rcases one with h|h
    · exact eq_of_subset_of_card_le (fun e m =>
        let g := in_load.mp m
        in_load.mpr ⟨g.1,h e g.1 g.2⟩) eq.ge
    · exact (eq_of_subset_of_card_le (fun e m =>
        let g := in_load.mp m
        in_load.mpr ⟨g.1,h e g.1 g.2⟩) eq.le).symm
  intro e m
  exact ⟨fun g => (in_load.mp (show e ∈ load D.E S false by
          rw [← a]; exact in_load.mpr ⟨m,g⟩)).2,
         fun g => (in_load.mp (show e ∈ load D.E S true by
          rw [a]; exact in_load.mpr ⟨m,g⟩)).2⟩

theorem trapped (t : D.Ends b) (s : L ⊆ D.A) (u : rim L ⊆ D.inside b) :
    verts L ⊆ b.val := by
  let O := verts L \ b.val
  have sub : O ⊆ D.U := sdiff_subset.trans (verts_mono s)
  have sat (v) (m : v ∈ O) :
      starV L v=3 ∧ (∀ e ∈ D.E, net.hit v e → e ∈ edges L) := by
    obtain ⟨l,n⟩ := mem_sdiff.mp m
    refine saturate l (fun e he h => n ?_)
    obtain ⟨a,c⟩ := D.ends_in (u he)
    exact h.elim (fun x => x ▸ a) fun x => x ▸ c
  have full (v) (m : v ∈ O) : net.degree D.E v=3 := by
    have h := vertex_degree (mem_sdiff.mp m).1
    rw [(sat v m).1,if_neg (by decide : (3:ℕ) ≠ 1)] at h
    have z := card_le_card (filter_subset_filter (net.hit v) (edges_mono s))
    exact Nat.le_antisymm (degree_at_most ..) (h.ge.trans z)
  have fromL (e) (h : e ∈ D.E) (a : net.left e ∈ O) : net.right e ∈ verts L :=
    (edges_ends ((sat _ a).2 _ h (.inl rfl))).2
  have fromR (e) (h : e ∈ D.E) (a : net.right e ∈ O) : net.left e ∈ verts L :=
    (edges_ends ((sat _ a).2 _ h (.inr rfl))).1
  have matesO (e) (m : e ∈ D.pairs) : net.left e ∈ O ↔ net.right e ∈ O := by
    have y := D.inPairs.mp m
    have z := D.edge_sub y
    have k := not_congr (D.mates y b)
    exact ⟨fun g => mem_sdiff.mpr ⟨fromL e z g,k.mp (mem_sdiff.mp g).2⟩,
           fun g => mem_sdiff.mpr ⟨fromR e z g,k.mpr (mem_sdiff.mp g).2⟩⟩
  have both := D.close sub full matesO (by
    rcases t with f|f
    · exact .inl fun e m g => mem_sdiff.mpr ⟨fromL e m g,
        fun a => (mem_sdiff.mp g).2 (D.lockR f m a)⟩
    · exact .inr fun e m g => mem_sdiff.mpr ⟨fromR e m g,
        fun a => (mem_sdiff.mp g).2 (D.lockL f m a)⟩)
  intro v hv
  by_contra n
  have o : v ∈ O := mem_sdiff.mpr ⟨hv,n⟩
  have bad := D.flat.linked.good.conn (fun a => a ∈ O) both v (sub o) o _ (D.rep_active b)
  exact (mem_sdiff.mp bad).2 (D.rep_in b)
end World
end Hex.Honey
