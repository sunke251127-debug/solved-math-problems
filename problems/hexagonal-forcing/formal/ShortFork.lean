import BalancedLeaf
import NearAll4
import OctStructure

/-! Remove the overlap exactly. With two or three regions the
relative order of the arms matters as soon as their sizes differ. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
variable (D : World) {k n p q : ℕ} {i j r : D.Area} {t u : D.Gate}
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000


theorem four_branch (hk : 3≤k) (a : Optimal D.A k) (w : D.joint i={t})
    (b : D.tag i=4) : D.BranchList i t branch4 :=
  D.loose_leaf hk a w (D.pos_tag b (by decide)) ((D.more_sizes hk a i).1 b).2 (by decide)
    loose2 nearAll4

theorem small_gap (hk : 3≤k) (a : Optimal D.A k) (n : i ≠ j)
    (d : (D.figures i).q=2 ∨ (D.figures i).q=5) :
    D.gap j ≤ 1 ∧ ((D.figures j).q=8 → D.gap j=1) := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have g (u) := (D.component_price hk l z u).2.2.2
  have s : D.gap i+D.gap j ≤ (((k-3)%4:ℕ):ℤ) := by
    rw [← D.gaps hk l z,← sum_pair n]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => le_trans (by positivity) (g x))
  have x := g i
  have y := g j
  have h : 2≤D.gap i := by
    rcases d with v|v <;> simp [tagBit,tag,v] at x <;> omega
  refine ⟨by omega,fun b => ?_⟩
  simp [tagBit,tag,b] at y
  omega

theorem join_whole (hk : 3≤k) (a : Optimal D.A k)
    (x : D.JoinAt j i t) (y : D.JoinAt j r u) (ne : t ≠ u)
    (sz : (D.clip j).card+(D.clip i).card+(D.clip r).card=H k) :
    D.A=D.clip j ∪ D.wing j i t ∪ D.wing j r u := by
  have ht := D.trim_optimal hk a t
  have hu := D.trim_optimal hk a u
  obtain ⟨sx,ex⟩ := D.wing_size ht x.count x.near x.parent
  obtain ⟨sy,ey⟩ := D.wing_size hu y.count y.near y.parent
  have h := (D.wings_apart j x.own y.own ne).disj
  have dx := D.wing_disjoint x.sep x.near x.parent
  have dy := D.wing_disjoint y.sep y.near y.parent
  symm
  apply eq_of_subset_of_card_le (union_subset (union_subset (D.clip_card (ht.small j)).1 sx) sy)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dy,h⟩),
    card_union_of_disjoint dx,ex,ey,sz,a.2.2.2]

def ShortLayout : Prop :=
  ∃ (j i r : D.Area) (t u : D.Gate), t ∈ D.zeroPorts j ∧ u ∈ D.zeroPorts j ∧ t ≠ u ∧
    D.JoinAt j i t ∧ D.JoinAt j r u ∧ (D.figures r).q=6 ∧
    (((D.figures j).q=2 ∧ (D.figures i).q=6) ∨ ((D.figures j).q=6 ∧ (D.figures i).q=2))

theorem short_fork (a : Optimal D.A 6) (s : D.ShortOrder) : D.ShortLayout := by
  obtain ⟨c,b,v,w,d,f,h,e⟩ := s
  have l : b ≠ v := by rintro rfl;omega
  have m : b ≠ w := by rintro rfl;omega
  have all : ({b,v,w} : Finset D.Area)=univ := eq_univ_of_card _ (by simp [l,m,e,c])
  have p (i : D.Area) (n : i ≠ b) : (D.figures i).q=6 := by
    have z : i ∈ ({b,v,w} : Finset D.Area) := by rw [all];simp
    simp [n] at z
    rcases z with rfl|rfl <;> assumption
  have h (i : D.Area) : (D.figures i).q=2 ∨ (D.figures i).q=6 := by
    by_cases n : i=b
    · exact Or.inl (n ▸ d)
    exact Or.inr (p i n)
  obtain ⟨j,t,u,v₁,v₂,ne⟩ := D.short_middle (by decide) a c h
  obtain ⟨i,r,x,y,z,cover⟩ := D.join_two (by decide) a c (mem_filter.mp v₁).1 (mem_filter.mp v₂).1 ne
  have a' : b ∈ ({i,r,j} : Finset D.Area) := by rw [cover];simp
  simp only [mem_insert,mem_singleton] at a'
  rcases a' with rfl|rfl|rfl
  · exact ⟨_,_,_,_,_,v₁,v₂,ne,x,y,p _ z.symm,Or.inr ⟨p _ x.sep.symm,d⟩⟩
  · exact ⟨_,_,_,_,_,v₂,v₁,ne.symm,y,x,p _ z,Or.inr ⟨p _ y.sep.symm,d⟩⟩
  exact ⟨_,_,_,_,_,v₁,v₂,ne,x,y,p _ y.sep,Or.inl ⟨d,p _ x.sep⟩⟩

end Hex.Honey.World
