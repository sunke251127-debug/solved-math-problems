import Core
import Double
import OffsetData

namespace Hex.Honey.Sector
open Finset
variable {Y : Type} [Fintype Y] (Q : Sector Y) {i : Y} {p : Pt}
abbrev hull := Q.core ∪ coat Q.core Q.band

theorem band_flat : chi Q.band=Q.qnum := by
  rw [band,Q.T.euler,sum_congr rfl (fun i _ => (Q.solid i).chi_eq),
    sum_const,nsmul_eq_mul,mul_one]
theorem band_dis : Disjoint Q.A Q.band := by
  apply disjoint_left.mpr
  intro p m a
  exact Q.free_of_tags m (Q.T.merge_sub _ a)
theorem core_dis : Disjoint Q.core Q.band := Q.band_dis.mono_left Q.csub
theorem hull_dis : Disjoint Q.hull Q.band :=
  disjoint_union_left.mpr ⟨Q.core_dis,coat_right ..⟩

theorem core_flat (h : Q.core.Nonempty) : Flat Q.core :=
  Q.flat.prune Q.csub h Q.slim
theorem hull_includes (h : Q.core.Nonempty) : Q.A ⊆ Q.hull := by
  intro p m
  rw [hull,mem_union]
  by_cases t : p ∈ Q.core
  · exact .inl t
  obtain ⟨q,n,g⟩ := degree_pos.mp (close_to_core Q.flat.linked Q.csub h Q.slim m t)
  exact .inr (in_coat.mpr ⟨⟨q,n,g.symm⟩,t,disjoint_left.mp Q.band_dis m⟩)

theorem hull_connected (h : Q.core.Nonempty) : Meets (Q.hull ∪ Q.band) := by
  apply Q.T.stays ((Q.core_flat h).linked.coated _)
  intro i m
  obtain ⟨p,n,g⟩ := Q.chosen m
  exact ⟨p,Q.hull_includes h n,degree_pos.mp (Q.tag.mp g)⟩

theorem hull_exposes (h : Q.core.Nonempty) :
    2*Q.qnum+joinN Q.hull Q.band ≤ along Q.hull Q.band := by
  have a (i) (m : i ∈ Q.near) : 2+joinN Q.hull (Q.T.set i) ≤ along Q.hull (Q.T.set i) := by
    obtain ⟨p,n,g⟩ := Q.chosen m
    exact contact_capacity (Q.hull_dis.mono_right (Q.T.subset m))
      ((Q.regular i).supported n (Q.tag.mp g) (Q.hull_includes h n))
  have b := sum_le_sum a
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm,← Q.T.joined Q.hull_dis,
    ← Q.T.boundary_card] at b
  exact b

theorem sides :
    twice Q.core Q.band+Q.extent=segs Q.core Q.band ∧
      2*Q.extent ≤ segs Q.core Q.band := by
  have t (i) := ((Q.regular i).restrict Q.csub).count
  rw [band,Q.T.repeats Q.core_dis,Q.T.shared_card,extent,mul_sum,← sum_add_distrib]
  exact ⟨sum_congr rfl (fun i _ => (t i).1),sum_le_sum (fun i _ => (t i).2.1)⟩

theorem core_join (a : Q.y=0) : joinN Q.core Q.band=Q.lines := by
  have t (i) (m : i ∈ Q.near) : joinN Q.core (Q.T.set i)=
      if 2 ≤ Q.len i then 1 else 0 := by
    have u := ((Q.regular i).restrict Q.csub).count
    have n := Q.near_iff.mp m
    have g := Q.one i n
    have v := (Q.regular i).count
    have b := Q.length_core a i
    split
    next l =>
      have eq : contact Q.core (Q.T.set i)=contact Q.A (Q.T.set i) := by
        apply eq_of_subset_of_card_le (filter_subset_filter _ Q.csub)
        exact (b.trans (if_pos l)).ge
      have y : along (Q.T.set i) Q.core=along (Q.T.set i) Q.A := by
        unfold along
        congr 1
        refine Subset.antisymm (inter_subset_inter (Subset.refl _) (verts_mono Q.csub)) ?_
        intro w k
        obtain ⟨r,s⟩ := mem_inter.mp k
        obtain ⟨p,mp,c⟩ := mem_verts.mp s
        have tag := (touch_iff (disjoint_left.mp (Q.apart i) mp)).mp
          ⟨w,mem_inter.mpr ⟨c,(mem_filter.mp r).1⟩⟩
        have cc : p ∈ contact Q.core (Q.T.set i) := by rw [eq];exact mem_filter.mpr ⟨mp,tag⟩
        exact mem_inter.mpr ⟨r,mem_verts.mpr ⟨p,(mem_filter.mp cc).1,c⟩⟩
      rw [if_pos l] at b
      unfold len at b
      omega
    next l =>
      rw [if_neg l] at b
      exact no_join ((Q.apart i).mono_left Q.csub)
        (by rw [← contact_pos ((Q.apart i).mono_left Q.csub),b];simp)
  rw [band,Q.T.joined Q.core_dis,sum_congr rfl t,← count_sum]
  rfl

theorem zero_extent (a : Q.y=0) (g : Q.lines=0) : Q.extent=0 := by
  apply sum_eq_zero
  intro i m
  rw [Q.length_core a,if_neg]
  intro b
  have t := Q.is_long.mpr b
  rw [card_eq_zero.mp g] at t
  exact notMem_empty _ t

theorem expansion (a : Q.y=0) (h : Q.core.Nonempty) :
    Nonempty (Offset Q.x Q.z Q.qnum) :=
  (Q.core_flat h).offset Q.core_dis (Q.hull_connected h) Q.band_flat
    (Q.hull_exposes h) Q.sides.1 Q.sides.2 (Q.core_join a) (Q.extent_ge a)
    (Q.zero_extent a) (Q.extent_eq a) (Q.core_size a)

theorem valid : RegionShape Q.x Q.y Q.z Q.qnum := by
  by_cases a : Q.y=0
  · by_cases h : Q.core.Nonempty
    · exact .expanded a (Q.expansion a h).some
    obtain ⟨u,v,w⟩ := Q.empty_case a h
    exact .clique a u v w
  obtain ⟨x,y,z,n⟩ := Q.double_case a
  exact .double x y z n
def data : Region := ⟨Q.x,Q.y,Q.z,Q.qnum,Q.valid⟩
end Hex.Honey.Sector
