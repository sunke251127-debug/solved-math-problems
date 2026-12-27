import ClipFields

/-! A maximum row on a clipped patch is exactly the restriction of
an order state. The extension can be made constant on every other area. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i j : D.Area} {t : D.Gate}
variable {v u : V} {b : D.Block} {X : Finset V} {f : State}

theorem smooth_extend (h : (D.sector i).Compact) (r : D.Smooth i f) :
    ∃ s, OrderStates D.le s ∧ (∀ v ∈ verts (D.clip i), f v=s (D.lab v)) ∧
      ∀ j, j ≠ i → D.Uniform s j := by
  choose! u m e using fun b (a : b ∈ D.sites i) => D.atSite.mp a
  obtain ⟨g,x⟩ := D.variation (f ∘ u) i
  let F : State := fun v => if D.lab v ∈ D.middles i then f v else g (D.lab v)
  have extn {v} (a : D.lab v ∉ D.middles i) : F v=g (D.lab v) := if_neg a
  have near {v} (a : v ∈ verts (D.clip i)) : F v=f v := by
    have z := D.clip_label a
    by_cases w : D.lab v ∈ D.middles i
    · exact if_pos w
    have d : D.lab v ∈ D.tops :=
      Classical.byContradiction (fun n => w (D.atMiddle.mpr ⟨z,n⟩))
    let t : D.Gate := ⟨D.lab v,d⟩
    have y := D.in_eye (i:=i) (t:=t) (verts_mono subset_union_left (m _ z)) (e _ z)
    exact (extn w).trans ((x.1 _ z).trans
      (r.eye t ((D.near i t).mp z) _ y _ (D.in_eye a rfl)))
  have away {j} (n : j ≠ i) {v} (a : D.lab v ∈ D.sites j) : F v=g (D.lab v) :=
    extn (fun y => n (D.middle_unique y _ a))
  have top {v} {t : D.Gate} (l : D.lab v=t.val) : F v=g t.val := by
    have y : D.lab v ∈ D.tops := l.symm ▸ t.property
    exact (extn (fun w => (D.atMiddle.mp w).2 y)).trans (congrArg g l)
  have leg : Legal D.patch F := by
    constructor
    · intro p q a
      obtain ⟨z,d,y⟩ := mem_edges.mp ((edge_repr (A:=D.A) ..).mpr a)
      obtain ⟨b,w⟩ := sides_ends y
      change B p ∈ corners z at b
      change W q ∈ corners z at w
      rcases D.cell_split d with ⟨j,l⟩|⟨t,l⟩
      · have a₁ := mem_verts.mpr ⟨z,l,b⟩
        have a₂ := mem_verts.mpr ⟨z,l,w⟩
        by_cases n : j=i
        · subst j
          rw [near (verts_mono subset_union_left a₁),near (verts_mono subset_union_left a₂)]
          exact r.edge p q ((edge_repr ..).mp (mem_edges.mpr ⟨_,mem_union_left _ l,y⟩))
        have s := D.atVertex a₁
        have t := D.atVertex a₂
        rw [away n s,away n t,x.2 _ n _ s _ t]
        exact id
      rw [top (D.room_label (t:=t) l b),top (D.room_label (t:=t) l w)]
      exact id
    intro p q a
    have c : D.lab (B p)=D.lab (W q) := D.matched (e:=(p,q)) a
    by_cases z : D.lab (B p) ∈ D.middles i
    · have w := (D.bulk_iff (edges_ends (D.edge_sub (e:=(p,q)) a)).1).mpr z
      exact (if_pos z).trans ((r.bulk p q a w).trans
        (show F (W q)=f (W q) from if_pos (c ▸ z)).symm)
    exact (extn z).trans ((congrArg g c).trans (extn (c ▸ z)).symm)
  obtain ⟨w,v⟩ := D.read leg
  refine ⟨_,w,fun y a => (near a).symm.trans (v _ (verts_mono (D.clip_card h).1 a)).symm,?_⟩
  intro j n b d t a
  obtain ⟨y,r,rfl⟩ := D.atSite.mp d
  obtain ⟨z,l,rfl⟩ := D.atSite.mp a
  rw [v _ (D.site_sub j r),v _ (D.site_sub j l),away n d,away n a]
  exact x.2 _ n _ d _ a

theorem read_clip (h : (D.sector i).Compact) (x : Maximum (· ∈ D.clip i) X) :
    ∃ s, OrderStates D.le s ∧ ∀ v ∈ verts (D.clip i), truth X v=s (D.lab v) := by
  obtain ⟨s,g,m,_⟩ := D.smooth_extend h (D.smooth_clip h x)
  exact ⟨s,g,m⟩

theorem rows_iff (h : (D.sector i).Compact) {s : D.Block → Bool} :
    (∃ X, Maximum (· ∈ D.clip i) X ∧ ∀ v ∈ verts (D.clip i), truth X v=s (D.lab v)) ↔
    D.OnSites i s := by
  constructor
  · rintro ⟨X,y,m⟩
    obtain ⟨g,a,d⟩ := D.read_clip h y
    have z : ∀ b ∈ D.sites i, s b=g b := by
      intro b k
      obtain ⟨v,n,rfl⟩ := D.atSite.mp k
      have p : v ∈ verts (D.clip i) := verts_mono subset_union_left n
      exact (m _ p).symm.trans (d _ p)
    intro b k t l
    rw [z _ k,z _ l]
    exact a _ _
  intro a
  obtain ⟨g,d⟩ := D.variation s i
  obtain ⟨X,y,m⟩ := D.write_clip h (D.stay_order d a)
  exact ⟨X,y,fun v n => (m _ n).trans (d.1 _ (D.clip_label n))⟩

end Hex.Honey.World
