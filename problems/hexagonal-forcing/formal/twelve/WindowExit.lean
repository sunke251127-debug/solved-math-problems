import WindowClip
import CellQuestions

/-! Every contact through the outer boundary of a clip lies in a shared pair. Two separated groups of contacts force two different joints. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k n : ℕ}

variable {p q : Pt} {S T X Y : Finset Pt}

theorem clip_exit (hk : 3≤k) (a : Optimal D.A k)
    (u : p ∈ D.clip i) (v : q ∈ D.A) (b : q ∉ D.clip i) (d : Adj p q) :
    ∃ t ∈ D.joint i, p ∈ (D.sector i).sight t := by
  rcases mem_union.mp u with r|r
  · exact (b (D.near_in_clip r v d)).elim
  obtain ⟨t,f,z⟩ := (D.sector i).in_visible.mp r
  obtain ⟨x,y,w⟩ := d.common
  have e := D.overlap hk a (D.optimal_compact hk a i)
    (mem_verts.mpr ⟨p,u,y⟩) (mem_verts.mpr ⟨q,mem_sdiff.mpr ⟨v,b⟩,w⟩)
  have l := (mem_filter.mp e).2
  rw [D.room_label (t:=t) (mem_filter.mp z).1 y] at l
  exact ⟨_,(D.near_shared ((D.near i t).mpr f)).mpr l,z⟩

theorem one_side_exit (hk : 3≤k) (a : Optimal D.A k) (e : D.A=D.clip i ∪ X ∪ Y)
    (f : Apart (D.clip i \ S) X) (h : Apart X Y)
    (c : Disjoint (D.clip i) X) (l : X.card=35) (b : D.A.card=101) :
    ∃ t ∈ D.joint i, ∃ x ∈ S, x ∈ (D.sector i).sight t := by
  have s : X ⊆ D.A := by rw [e];exact subset_union_right.trans subset_union_left
  obtain ⟨p,v,w,q,m,d⟩ := Grow.frontier_cell (card_pos.mp (by omega : 0<X.card))
    D.flat.linked s (by omega)
  have z : p ∈ D.clip i := by
    rcases mem_union.mp (show p ∈ D.clip i ∪ X ∪ Y by rwa [← e]) with g|g
    · exact (mem_union.mp g).resolve_right w
    exact (h q m p g (.inr d)).elim
  obtain ⟨t,u,o⟩ := D.clip_exit hk a z (s m) (disjoint_right.mp c m) d.symm
  exact ⟨t,u,p,Classical.byContradiction (fun n => f _ (mem_sdiff.mpr ⟨z,n⟩) _ m (.inr d.symm)),o⟩

theorem two_exits (a : Optimal D.A 12) (e : D.A=D.clip i ∪ X ∪ Y)
    (f : Apart (D.clip i \ S) X) (g : Apart (D.clip i \ T) Y)
    (h : Apart X Y) (z : Apart S T)
    (c : Disjoint (D.clip i) X) (d : Disjoint (D.clip i) Y)
    (l : X.card=35) (r : Y.card=35) : 2≤(D.joint i).card := by
  have b : D.A.card=101 := a.2.2.2.trans (by rw [formula];decide)
  obtain ⟨s,m,p,y,u⟩ := D.one_side_exit (by decide) a e f h c l b
  obtain ⟨t,n,q,w,v⟩ := D.one_side_exit (by decide) a (e.trans (union_right_comm _ _ _))
    g h.symm d r b
  apply one_lt_card.mpr
  refine ⟨s,m,t,n,?_⟩
  rintro rfl
  obtain ⟨x,a₁,a₂⟩ := (D.sector i).chosen (D.at_joint.mp m).1
  obtain ⟨j,eq,_⟩ := (D.sector i).sight_dir (D.optimal_compact (by decide) a i) a₁ a₂
  rw [eq,mem_insert,mem_singleton] at u v
  apply z p y q w
  rcases u with rfl|rfl <;> rcases v with rfl|rfl
  · exact .inl rfl
  · exact .inr (next_adj x j)
  · exact .inr (next_adj x j).symm
  exact .inl rfl

end Hex.Honey.World
