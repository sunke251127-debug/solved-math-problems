import Seam
import RunCount
namespace Hex.Honey
open Finset
variable {A D : Finset Pt} {p : Pt} {C : Cells} {n : ℕ}

theorem Flat.unite (a : Flat A) (b : Flat D) (d : Disjoint A D)
    (h : joinN A D=1) (t : 0 < segs A D) : Flat (A ∪ D) := by
  obtain ⟨p,m,q,u,g⟩ := (adjacent_segs d).mp t
  apply (flat_iff (a.non.mono subset_union_left) (a.linked.union b.linked m u g)).mpr
  have := join_chi d
  rw [a.chi_eq,b.chi_eq,h] at this
  omega

theorem flat_one (p : Pt) : Flat {p} := by
  have m : Meets {p} := by
    intro P _ a h t b g
    rw [mem_singleton] at h g
    rwa [g,← h]
  exact (flat_iff (singleton_nonempty _) m).mpr (chi_one _)

theorem arc_count (h : ArcOfSides (fun p => p ∈ A) p) :
    0 < degreeA A p ∧ six (turn (ringBits A p))+1=degreeA A p := by
  let pattern (s w : I) : Mask := fun i => decide ((i.val+6-s.val)%6 < w.val)
  have a : ∀ s w : I, 0 < w.val → 0 < six (pattern s w) ∧
      six (turn (pattern s w))+1=six (pattern s w) := by
    unfold pattern
    decide +kernel
  obtain ⟨s,w,c,d⟩ := h
  have t : ringBits A p=pattern s w := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [true_bits,show pattern s w i=true ↔ _ from decide_eq_true_iff]
    exact d i
  rw [degree_six,t]
  exact a s w c

theorem Flat.byArc (a : Flat A) (n : p ∉ A) (h : ArcOfSides (fun p => p ∈ A) p) :
    Flat (insert p A) := by
  have d := disjoint_singleton_left.mpr n
  have g := join_sum d
  rw [tips_formula d,segs_one n,twice_one n,twice_one_right] at g
  have k := arc_count h
  rw [← singleton_union]
  exact (flat_one p).unite a d (by omega) (by rw [segs_one n];exact k.1)

theorem Flat.cut_union {o} (a : Flat A) (b : Flat D)
    (s : lineEnd (fun p => p ∈ A) o) (t : lineStart (fun p => p ∈ D) o) :
    Flat (A ∪ D) := by
  have d : Disjoint A D := by
    rw [disjoint_left]
    intro p m n
    have := (s.2 p m).1
    have := (t.2 p n).1
    omega
  have h : edges A ∩ edges D={side o 0} := by
    ext e
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨u,v⟩
      obtain ⟨p,m,k⟩ := mem_edges.mp u
      obtain ⟨i,rfl⟩ := mem_sides.mp k
      have z := ((mem_side_edges ..).mp v).resolve_left (disjoint_left.mp d m)
      obtain ⟨r,eq⟩ := cut s t m z i rfl
      subst p
      have z : i=0 := dir_inj (add_left_cancel eq)
      rw [z]
    · rintro rfl
      exact ⟨has_edge (A:=A) s.1 _,(mem_side_edges ..).mpr (.inr t.1)⟩
  have one : segs A D=1 := by rw [segs,h,card_singleton]
  have two : 2 ≤ tips A D := by
    have z := hit_common (show side o 0 ∈ edges A ∩ edges D by rw [h]; simp)
    have sub : ({net.left (side o 0),net.right (side o 0)} : Finset V) ⊆ verts A ∩ verts D :=
      insert_subset z.1 (singleton_subset_iff.mpr z.2)
    simpa [tips,net,B,W] using card_le_card sub
  have k := join_sum d
  have w := tips_formula d
  exact a.unite b d (by omega) (by omega)

def translated (A : Finset Pt) (t : Pt) := A.image (fun p => t+p)
theorem Flat.move (m : Flat A) (t : Pt) : Flat (translated A t) := by
  have e : edges (translated A t)=(edges A).image (shifted t) := by
    ext e
    rw [mem_edges,mem_image]
    constructor
    · rintro ⟨a,g,y⟩
      obtain ⟨p,k,rfl⟩ := mem_image.mp g
      obtain ⟨i,rfl⟩ := mem_sides.mp y
      exact ⟨side p i,has_edge k i,by simp [side,shifted,add_assoc]⟩
    · rintro ⟨b,y,rfl⟩
      obtain ⟨p,k,w⟩ := mem_edges.mp y
      obtain ⟨i,rfl⟩ := mem_sides.mp w
      exact ⟨t+p,mem_image_of_mem _ k,mem_sides.mpr ⟨i,by simp [side,shifted,add_assoc]⟩⟩
  have v : verts (translated A t)=(verts A).image (moved t) := by
    ext v
    rw [mem_verts,mem_image]
    constructor
    · rintro ⟨a,g,y⟩
      obtain ⟨p,k,rfl⟩ := mem_image.mp g
      obtain ⟨i,rfl⟩ := mem_corners.mp y
      exact ⟨corner p i,has_vertex k i,by simp [corner,moved,add_assoc]⟩
    · rintro ⟨b,y,rfl⟩
      obtain ⟨p,k,w⟩ := mem_verts.mp y
      obtain ⟨i,rfl⟩ := mem_corners.mp w
      exact ⟨t+p,mem_image_of_mem _ k,mem_corners.mpr ⟨i,by simp [corner,moved,add_assoc]⟩⟩
  refine ⟨m.non.image _,?_,?_⟩
  · intro P step x a h y b
    obtain ⟨p,u,rfl⟩ := mem_image.mp a
    obtain ⟨q,w,rfl⟩ := mem_image.mp b
    refine m.linked (fun v => P (t+v)) ?_ p u h q w
    rintro i mi j mj ⟨k,rfl⟩
    exact step _ (mem_image_of_mem _ mi) _ (mem_image_of_mem _ mj) ⟨k,add_assoc ..⟩
  · rw [v,e,translated,card_image_of_injective _ (moved_inj _),
      card_image_of_injective _ (shifted_inj _),card_image_of_injective _ (fun _ _ => add_left_cancel)]
    exact m.euler

theorem Disk.flat (h : Disk C n) : ∃ A : Finset Pt, A.card=n ∧ C=(fun p => p ∈ A) ∧ Flat A := by
  induction h with
  | one p => exact ⟨{p},card_singleton _,by simp,flat_one p⟩
  | @grow S n _ p g arc ih =>
    obtain ⟨A,u,rfl,l⟩ := ih
    exact ⟨insert p A,by rw [card_insert_of_notMem g,u],by funext q;simp [or_comm],l.byArc g arc⟩
  | translate _ t ih =>
    obtain ⟨A,u,rfl,l⟩ := ih
    refine ⟨translated A t,by rw [translated,card_image_of_injective _ (fun _ _ => add_left_cancel),u],
      ?_,l.move t⟩
    funext a
    apply propext
    rw [shift,translated,mem_image]
    exact ⟨fun m => ⟨a-t,m,by rw [add_comm,sub_add_cancel]⟩,by
      rintro ⟨x,k,rfl⟩;simpa using k⟩
  | join _ _ o s t ih jh =>
    obtain ⟨A,u,rfl,l⟩ := ih
    obtain ⟨D,v,rfl,g⟩ := jh
    have d : Disjoint A D := by
      rw [disjoint_left]
      intro p m n
      have := (s.2 p m).1
      have := (t.2 p n).1
      omega
    exact ⟨A ∪ D,by rw [card_union_of_disjoint d,u,v],by funext p;simp [union],l.cut_union g s t⟩
end Hex.Honey
