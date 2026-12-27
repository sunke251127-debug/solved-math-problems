import Window
import WeightedRare

/-! Separation across any one shared terminal.  A vertex seen by two
incident regions must represent that very terminal. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {t : D.Gate} {p q x : Pt} {b : D.Block}

theorem twice_seen (n : i ≠ j) (a : t ∈ D.split.neighbors i)
    (g : t ∈ D.split.neighbors j) (m : b ∈ D.sites i) (l : b ∈ D.sites j) :
    b=t.val := by
  obtain ⟨u,f,h⟩ := D.variation (fun y => decide (y=t.val)) i
  have z := h j n.symm b l t.val ((D.near ..).mpr g)
  rw [f b m,f t.val ((D.near ..).mpr a)] at z
  simpa using z

theorem shared_gate {u : D.Gate} (n : i ≠ j)
    (a : t ∈ D.split.neighbors i) (g : t ∈ D.split.neighbors j)
    (b : u ∈ D.split.neighbors i) (l : u ∈ D.split.neighbors j) : u=t :=
  Subtype.ext (D.twice_seen n a g ((D.near ..).mpr b) ((D.near ..).mpr l))

noncomputable abbrev bare (i : D.Area) := (D.sector i).core
noncomputable abbrev eyes (i : D.Area) := (D.sector i).visible
noncomputable abbrev seen (i : D.Area) := D.bare i ∪ D.eyes i

theorem room_label (m : p ∈ D.room t.val) {v} (a : v ∈ corners p) : D.lab v=t.val := by
  have h := mem_verts.mpr ⟨p,m,a⟩
  rw [D.end_verts (D.gate t)] at h
  exact (D.labelled.mp h).2

theorem seen_site (m : p ∈ D.seen i) {v} (a : v ∈ corners p) :
    D.lab v ∈ D.sites i := by
  rcases mem_union.mp m with w|w
  · exact D.atVertex (mem_verts.mpr ⟨_,(D.sector i).csub w,a⟩)
  obtain ⟨u,b,d⟩ := (D.sector i).in_visible.mp w
  rw [D.room_label (t:=u) (mem_filter.mp d).1 a]
  exact (D.near ..).mpr b

theorem seen_off (h : (D.sector i).Compact) (m : p ∈ D.seen i)
    (n : p ∉ D.room t.val) {v} (a : v ∈ corners p) : D.lab v ≠ t.val := by
  rcases mem_union.mp m with w|w
  · have b := D.site_sub i (mem_verts.mpr ⟨_,(D.sector i).csub w,a⟩)
    intro z
    have u : v ∈ verts (D.room t.val) := by
      rw [D.end_verts (D.gate t)]
      exact D.labelled.mpr ⟨b,z⟩
    obtain ⟨q,c,l⟩ := mem_verts.mp u
    exact (D.sector i).core_far h w (i:=t) c ((share_corner a l).resolve_left (fun e => n (e.symm ▸ c)))
  obtain ⟨u,_,d⟩ := (D.sector i).in_visible.mp w
  have e : p ∈ D.room u.val := (mem_filter.mp d).1
  rw [D.room_label e a]
  exact fun g => n (g ▸ e)

theorem no_link (h : (D.sector i).Compact) (m : p ∈ D.seen i)
    (n : p ∉ D.room t.val) {y : Pt} (a : t ∈ D.split.neighbors i)
    (s : y ∈ D.room t.val ∨ ∃ j, i ≠ j ∧ t ∈ D.split.neighbors j ∧
      ∀ v ∈ corners y, D.lab v ∈ D.sites j) :
    ¬(p=y ∨ Adj p y) := by
  intro r
  obtain ⟨v,b,d⟩ : ∃ v, v ∈ corners p ∧ v ∈ corners y := by
    rcases r with rfl|r
    · exact ⟨_,has_corner p 0,has_corner p 0⟩
    · exact r.common
  apply D.seen_off h m n b
  rcases s with u|⟨j,l,w,f⟩
  · exact D.room_label u d
  · exact D.twice_seen l a w (D.seen_site m b) (f _ d)

theorem sight_at (h : (D.sector i).Compact) (r : p ∈ i.val)
    (l : p ∈ contact D.rest (D.room t.val)) (m : q ∈ D.seen i)
    (ne : ¬Adj p q) : q ∉ D.room t.val := by
  intro w
  rcases mem_union.mp m with g|g
  · exact disjoint_left.mp (D.diff i t) ((D.sector i).csub g) w
  · exact ne (((D.sector i).visible_pair h r (i:=t)
      ((D.sector i).tag.mpr (mem_filter.mp l).2) w).mp g)

theorem blocks_sight (h : (D.sector i).Compact) (r : p ∈ i.val)
    (l : p ∈ contact D.rest (D.room t.val)) (xq : x=q ∨ Adj x q) (ne : ¬ Adj p x)
    (m : q ∈ D.room t.val ∪ D.rest) (k : q ≠ p) (z : 0 < degreeA (D.room t.val) q) :
    x ∉ D.seen i := by
  intro e
  have a := (D.sector i).incident r (((D.sector i).tag (i:=t)).mpr (mem_filter.mp l).2)
  refine D.no_link h e (D.sight_at h r l e ne) a ?_ xq
  rcases mem_union.mp m with u|u
  · exact .inl u
  obtain ⟨j,v⟩ := zone_here u
  have y := ((D.sector j).tag (i:=t)).mpr z
  refine .inr ⟨j,?_,(D.sector j).incident v y,
    fun _ b => D.atVertex (mem_verts.mpr ⟨_,v,b⟩)⟩
  rintro rfl
  exact k ((D.sector i).unique_touch h ((D.sector i).tag_eq.mpr ⟨v,y⟩)
    ((D.sector i).tag_eq.mpr ⟨r,(D.sector i).tag.mpr (mem_filter.mp l).2⟩))

end Hex.Honey.World
