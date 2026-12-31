import RootTest
import PortDegrees
import TreeTwelve

/-! Lattice congruence preserves the exceptional area and the five-way classification. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {D E : World} {i r l : D.Area} {j h v : E.Area} {t : D.Gate}
variable {c : Bool} {F : Chart c} {k n : ℕ}
variable (e : E.A=D.A.image F.f)
include e

theorem place_adj_area (x : j.val=i.val.image F.f) (y : h.val=r.val.image F.f)
    (b : D.AdjArea i r) : E.AdjArea j h := by
  obtain ⟨n,t,u,v⟩ := b
  exact ⟨image_area_ne y x n,_,place_joint e x u,place_joint e y v⟩

theorem place_root_test (x : j.val=i.val.image F.f) (a : D.RootTest i) :
    E.RootTest j := by
  obtain ⟨u,w⟩ := place_degrees e x
  unfold RootTest
  rw [u,w]
  rcases a with b|⟨b,r,l,n,y,z,f,g⟩|b
  · exact .inl b
  · obtain ⟨h,m⟩ := place_area e r
    obtain ⟨v,p⟩ := place_area e l
    exact .inr (.inl ⟨b,h,v,image_area_ne m p n,place_adj_area e x m y,
      place_adj_area e x p z,(place_degrees e m).1.trans f,(place_degrees e p).1.trans g⟩)
  exact .inr (.inr b)

theorem place_gap_one (p : 0<n) (a : Optimal D.A (4*n+4)) (b : Optimal E.A (4*n+4))
    (x : j.val=i.val.image F.f) (g : D.gap i=1) : E.gap j=1 :=
  (E.gap_test p b j).mpr (place_root_test e x ((D.gap_test p a i).mp g))

theorem place_tree12 {s : Kind12} (a : Optimal D.A 12) (b : Optimal E.A 12)
    (x : j.val=i.val.image F.f) (w : D.Tree12 i s) : E.Tree12 j s := by
  have g := place_gap_one (n:=2) e (by decide) a b x w.gap
  obtain ⟨t,u⟩ := E.tree_of_twelve b g
  obtain ⟨f,d⟩ := place_degrees e x
  have v : t=s := Kind12.separates (by rw [u.code,w.code,f,d])
  exact v ▸ u

omit e in
theorem tree12_intrinsic {s t : Kind12} (a : Optimal D.A 12) (b : Optimal E.A 12)
    (z : Congruent D.A E.A) (u : D.Tree12 i s) (w : E.Tree12 j t) : s=t := by
  obtain ⟨c,F,e⟩ := z
  obtain ⟨h,x⟩ := place_area (D:=D) (E:=E) e i
  exact (Tree12.unique b (place_tree12 e a b x u) w).2

end Hex.Honey.World
