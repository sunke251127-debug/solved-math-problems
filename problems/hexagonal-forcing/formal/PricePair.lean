import Tiling
import PanelFit
import JointArms
import ForkTree

/-! A one-hub joint optimum has an ordered pair of leaf fees. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k d e : ℕ}
set_option maxHeartbeats 1600000

structure LeafFee (i : D.Area) (d : ℕ) : Prop where
  site : D.PathSite i
  away : i ∉ D.hubs
  fee_eq : D.fee i=d

def PricePair (d e : ℕ) : Prop :=
  ∃ j i r t u, j ∈ D.hubs ∧ D.JoinAt j i t ∧ D.JoinAt j r u ∧
    D.hue t.val ≠ D.hue u.val ∧ D.LeafFee i d ∧ D.LeafFee r e

theorem flip_pair (p : D.PricePair d e) : D.PricePair e d := by
  obtain ⟨j,i,r,t,u,m,x,y,o,b,c⟩ := p
  exact ⟨j,r,i,u,t,m,y,x,Ne.symm o,c,b⟩

theorem one_hub_pair (g : 7≤k) (l : k≤10) (a : Optimal D.A k)
    (s : ∀ i, D.PathSite i) : ∃ d e, e≤d ∧ k=7+d+e ∧ D.PricePair d e := by
  have hk : 3≤k := by omega
  have C := D.area_count_flat hk a fun i => (s i).flat
  have h := D.path_hubs hk a s
  obtain ⟨j,m⟩ := card_eq_one.mp (show D.hubs.card=1 by omega)
  have b : j ∈ D.hubs := by simp [m]
  obtain ⟨t,v,x⟩ := D.joint_colours hk a b true
  obtain ⟨u,z,y⟩ := D.joint_colours hk a b false
  have n : D.hue t.val ≠ D.hue u.val := by rw [x,y];decide
  obtain ⟨i,r,p,q,w,f⟩ := D.join_two hk a (by omega) v z (by rintro rfl;exact n rfl)
  have pj := p.sep
  have qj := q.sep
  have pair : D.PricePair (D.fee i) (D.fee r) :=
    ⟨j,i,r,t,u,b,p,q,n,⟨s i,by simp [m,pj],rfl⟩,⟨s r,by simp [m,qj],rfl⟩⟩
  have eq := D.sum_fee hk a
  have u := (s j).kind
  rw [if_pos b] at u
  rw [← f,sum_insert (by simp [pj,w]),sum_insert (by simp [qj]),sum_singleton,u] at eq
  rcases le_total (D.fee r) (D.fee i) with z|z
  · exact ⟨_,_,z,by omega,pair⟩
  exact ⟨_,_,z,by omega,D.flip_pair pair⟩

theorem leaf_rates (hk : 3≤k) (a : Optimal D.A k) (s : D.LeafFee i d) :
    (D.clip i).card=22+9*d ∧ D.target i=3+(d:ℤ) ∧
    (D.figures i).q=6+2*d ∧ (D.rows i).card=64*2^d := by
  have z := D.region_list hk a.2.2.1 a.2.2.2 i
  have w := (D.clip_card (D.optimal_compact hk a i)).2
  have u := D.fee_cast hk a i
  rw [gap,s.site.flat,s.fee_eq] at u
  have v := s.site.kind
  rw [if_neg s.away,s.fee_eq] at v
  have x := s.site.flat
  unfold Region.listed at z
  exact ⟨by omega,by omega,v⟩

theorem span_pair (hk : 3≤k) (a : Optimal D.A k) (v : k=7+d+e) (small : k≤10)
    (m : j ∈ D.hubs) (x : D.JoinAt j i t) (y : D.JoinAt j r u) (n : t≠u)
    (b : D.LeafFee i d) (c : D.LeafFee r e) :
    D.A=D.clip j ∪ D.wing j i t ∪ D.wing j r u := by
  have ht := D.trim_optimal hk a t
  have hu := D.trim_optimal hk a u
  obtain ⟨sx,ex⟩ := D.wing_size ht x.count x.near x.parent
  obtain ⟨sy,ey⟩ := D.wing_size hu y.count y.near y.parent
  have h := (D.wings_apart j x.own y.own n).disj
  have l := D.wing_disjoint x.sep x.near x.parent
  have z := D.wing_disjoint y.sep y.near y.parent
  symm
  apply eq_of_subset_of_card_le (union_subset (union_subset (D.clip_card (ht.small j)).1 sx) sy)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨z,h⟩),
    card_union_of_disjoint l,ex,ey,(D.clip_counts hk a j).2.1 m,(D.leaf_rates hk a b).1,
    (D.leaf_rates hk a c).1,a.2.2.2,formula]
  unfold sizeFormula
  split_ifs <;> omega

end Hex.Honey.World
