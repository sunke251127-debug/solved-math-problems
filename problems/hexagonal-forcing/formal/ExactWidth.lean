import WidthLocal
import OuterExact

/-! Treewidth of all area minimizers. Only the perfect matching and
the forcing threshold are needed to ensure an internal vertex. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A S U : Finset Pt} {B T F : Finset Seg} {e d : Seg} {v : V} {p : Pt}

variable {k j h r w : ℕ}

theorem World.buried_exists (D : World) (a : 2 ≤ forcing D.A) : (buried D.A).Nonempty := by
  have l := D.firm (witness_iff D.A)
  letI := D.area_non a l
  have t := D.gates_lower a l
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D.Gate by omega)
  obtain ⟨i,m⟩ := D.split.not_alone b
  have z : 0 < segs i.val (D.room b.val) := (D.split.at_i ..).mp m
  obtain ⟨p,y⟩ := card_pos.mp ((contact_pos (D.diff i b)).mpr z)
  obtain ⟨g,t⟩ := mem_filter.mp y
  obtain ⟨s,d⟩ := ((D.end_runs (D.gate b) (D.area_sub i) (D.diff i b)).run g t).2.2
  simp only [turn,Bool.and_eq_true,true_bits] at d
  exact ⟨_,in_buried.mpr ((star_full (D.area_sub i g) s).mpr
    ⟨D.room_sub _ d.1,D.room_sub _ d.2⟩)⟩

theorem forced_width (a : Hexagonal A) (m : HasPerfect A) (l : 2 ≤ forcing A) :
    3 ≤ treewidth A := by
  obtain ⟨M,t⟩ := m
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a,t⟩
  exact width_three (D.buried_exists l)

theorem width_excess (a : Hexagonal A) (m : HasPerfect A) (s : A.card=H (forcing A)+r) :
    treewidth A ≤ 3+r := by
  have b := outer_bound a m
  have d : (enclosed A A).card+(outerLayer A).card=A.card :=
    card_filter_add_card_filter_not (s:=A) (Wrapped A)
  have z := (flat_iff_holeFree.mpr a).width_upper
  omega

theorem optimal_width (a : Hexagonal A) (m : HasPerfect A) (s : A.card=H (forcing A)) :
    treewidth A=if forcing A=1 then 2 else 3 := by
  split
  next t =>
    rw [t,formula] at s
    change A.card=1 at s
    have b := (flat_iff_holeFree.mpr a).width_area
    have c := width_two a.1
    omega
  next t =>
    obtain ⟨M,p⟩ := m
    let D : World := ⟨A,M,flat_iff_holeFree.mpr a,p⟩
    have b : 1 ≤ forcing A := D.positive (witness_iff _)
    exact le_antisymm (width_excess (r:=0) a ⟨_,p⟩ s) (forced_width a ⟨_,p⟩ (by omega))

def WidthRealizes (k h w : ℕ) := ∃ A : Finset Pt,
  Hexagonal A ∧ HasPerfect A ∧ forcing A=k ∧ A.card=h ∧ treewidth A=w

theorem width_three_all (l : 2 ≤ k) (r : ℕ) : WidthRealizes k (H k+r) 3 := by
  obtain ⟨A,a,m,b,u,c⟩ := no_center (by omega : 1 ≤ k) r
  have z := (flat_iff_holeFree.mpr a).width_upper
  exact ⟨A,a,m,b,u,le_antisymm (by omega) (forced_width a m (by omega))⟩

theorem width_four_all (l : 9 ≤ k) (b : 1 ≤ r) : WidthRealizes k (H k+r) 4 := by
  have t : 1 ≤ innerLimit k := by unfold innerLimit;omega
  obtain ⟨A,a,m,g,u,c⟩ := inner_interval (by omega : 1 ≤ k) b t
  exact ⟨A,a,m,g,u,(flat_iff_holeFree.mpr a).exact_four c⟩

theorem first_four_width (l : 1 ≤ k) :
    WidthRealizes k (H k+1) 4 ↔ 9 ≤ k := by
  refine ⟨?_,fun t => width_four_all t le_rfl⟩
  rintro ⟨A,a,m,b,u,c⟩
  have z := (flat_iff_holeFree.mpr a).width_upper
  have h := (near_minimum (e:=1) l (by omega) (enclosed A A).card).mp ⟨A,a,m,b,u,rfl⟩
  unfold innerLimit at h
  split at h <;> omega

theorem one_more_width (l : 2 ≤ k) :
    WidthRealizes k (H k+1) w ↔ w=3 ∨ (w=4 ∧ 9 ≤ k) := by
  constructor
  · rintro ⟨A,a,m,b,u,c⟩
    have z := forced_width a m (by omega)
    have q := width_excess (r:=1) a m (by rw [b,u])
    by_cases d : w=3
    · exact .inl d
    exact .inr ⟨by omega,(first_four_width (by omega : 1 ≤ k)).mp ⟨A,a,m,b,u,by omega⟩⟩
  rintro (rfl|⟨rfl,t⟩)
  · exact width_three_all l 1
  exact width_four_all t le_rfl
end Hex.Honey
