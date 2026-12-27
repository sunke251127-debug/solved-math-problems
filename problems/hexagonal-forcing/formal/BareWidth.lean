import WidthLocal
import TreeGlue
import Prune
import DiskFlat

/-! The exact threshold for width two. In the absence of internal
vertices the dual has a leaf, whose hexagon can be glued back along an edge. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A S U : Finset Pt} {B T F : Finset Seg} {e d : Seg} {v : V} {p : Pt}

theorem buried_sub (s : S ⊆ A) : buried S ⊆ buried A := by
  intro v h
  have t : starV S v ≤ starV A v := card_le_card (filter_subset_filter _ s)
  have := in_buried.mp h
  have := star_limit A v
  exact in_buried.mpr (by omega)

theorem Flat.face_leaf (a : Flat A) (b : buried A=∅) : ∃ p ∈ A, degreeA A p ≤ 1 := by
  have x := chi_span A
  rw [a.chi_eq,b,card_empty] at x
  by_contra! no
  have q := sum_le_sum (s:=A) (f:=fun _ => 2) (g:=degreeA A)
    (fun p h => Nat.succ_le_of_lt (no p h))
  rw [degree_internal,sum_const,nsmul_eq_mul,Nat.cast_id] at q
  omega

theorem width_cell (p : Pt) : treewidth {p}=2 :=
  le_antisymm (by simpa using (flat_one p).width_area) (width_two (singleton_nonempty _))

theorem Flat.bare (a : Flat A) (b : buried A=∅) : treewidth A ≤ 2 := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain ⟨p,m,c⟩ := a.face_leaf b
    rcases (A.erase p).eq_empty_or_nonempty with d|d
    · have h := insert_erase m
      rw [d] at h
      rw [← h]
      exact (width_cell p).le
    obtain ⟨q,k⟩ := d
    have da : (A.erase p).Nonempty := ⟨q,k⟩
    obtain ⟨_,w,i,rfl⟩ := a.linked.contact m (mem_erase.mp k).2 (mem_erase.mp k).1.symm
    have uniq (j) (u : p+dir j ∈ A) : j=i :=
      card_le_one.mp c _ (in_links.mpr u) _ (in_links.mpr w)
    have z : Slim A p := by
      rintro _ n _ h ⟨l,rfl⟩ ⟨r,rfl⟩
      exact .inl (by rw [uniq _ n,uniq _ h])
    have low := ih _ (erase_ssubset m) (a.trim m z da)
      (by have s := buried_sub (erase_subset p A); rw [b] at s; simpa using s)
    have left : side p i ∈ edges {p} := has_edge (mem_singleton_self p) i
    have right : side p i ∈ edges (A.erase p) := (mem_side_edges ..).mpr (.inr
      (mem_erase.mpr ⟨(Adj.ne (show Adj p (p+dir i) from ⟨_,rfl⟩)).symm,w⟩))
    have g : ∀ v ∈ verts {p}, v ∈ verts (A.erase p) → net.hit v (side p i) := by
      intro v u j
      rw [verts_one] at u
      obtain ⟨l,rfl⟩ := mem_corners.mp u
      rw [corner_verts] at j
      rw [side_hit]
      rcases j.resolve_left (notMem_erase p A) with f|f
      · exact .inl (by rw [uniq _ (mem_erase.mp f).2])
      have y := uniq _ (mem_erase.mp f).2
      exact .inr (by rw [← y,show ∀ n : I, n+1-1=n by decide +kernel])
    have s := (width_le.mp (width_cell p).le).glue (width_le.mp low) left right g
    rw [← verts_union,← edges_union,singleton_union,insert_erase m] at s
    exact width_le.mpr s

theorem Flat.width_two_iff (a : Flat A) : treewidth A=2 ↔ buried A=∅ := by
  constructor
  · intro h
    exact not_nonempty_iff_eq_empty.mp (fun n => by have := width_three n;omega)
  exact fun z => le_antisymm (a.bare z) (width_two a.non)

theorem Flat.width_three_iff (a : Flat A) :
    treewidth A=3 ↔ (buried A).Nonempty ∧ enclosed A A=∅ := by
  constructor
  · intro h
    exact ⟨by by_contra n; have := a.bare (not_nonempty_iff_eq_empty.mp n);omega,a.width_iff.mp h.le⟩
  exact fun z => le_antisymm (a.width_iff.mpr z.2) (width_three z.1)
end Hex.Honey
