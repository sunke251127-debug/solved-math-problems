import SixteenRows
import TreeIntrinsic

/-! The two leaf counts are independent of a perfect matching and are preserved by reflections and rotations. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {D E : World} {i r l : D.Area} {j h v : E.Area} {t : D.Gate}
variable {c : Bool} {F : Chart c} {k n : ℕ}
variable (e : E.A=D.A.image F.f)
include e


theorem place_tip (s : D.Rooted r) (y : h.val=r.val.image F.f)
    (x : j.val=i.val.image F.f) (m : i ∈ D.tipSet r) : j ∈ E.tipSet h := by
  obtain ⟨u,d⟩ := mem_filter.mp m
  obtain ⟨a,b⟩ := D.in_sinkSet.mp u
  obtain ⟨p,q⟩ := place_degrees e x
  refine mem_filter.mpr ⟨E.in_sinkSet.mpr ⟨image_area_ne x y a,?_⟩,q.trans d⟩
  intro z
  have := (E.atHub.mp z).1
  have := p.trans (s.six a b).1
  omega

theorem place_first_tip (s : D.Rooted r) (w : E.Rooted h) (y : h.val=r.val.image F.f)
    (x : j.val=i.val.image F.f) (m : i ∈ D.firstTips r) : j ∈ E.firstTips h := by
  obtain ⟨u,d⟩ := mem_inter.mp m
  have b := place_tip e s y x u
  exact mem_inter.mpr ⟨b,(w.tip_at_root b).mpr
    (place_adj_area e y x ((s.tip_at_root u).mp d))⟩

theorem tip_limits (s : D.Rooted r) (w : E.Rooted h) (y : h.val=r.val.image F.f) :
    (D.tipSet r).card ≤ (E.tipSet h).card ∧
    (D.firstTips r).card ≤ (E.firstTips h).card := by
  choose f p using place_area e
  have v : Function.Injective f := by
    intro a b u
    by_contra t
    exact image_area_ne (p a) (p b) t u
  exact ⟨card_le_card_of_injOn f (fun i a => place_tip e s y (p i) a) v.injOn,
    card_le_card_of_injOn f (fun i a => place_first_tip e s w y (p i) a) v.injOn⟩

theorem place_signature (s : D.Rooted r) (w : E.Rooted h) (y : h.val=r.val.image F.f) :
    E.rootData h=D.rootData r := by
  obtain ⟨u,v⟩ := place_degrees e y
  obtain ⟨b,d⟩ := tip_limits e s w y
  obtain ⟨g,j⟩ := tip_limits (place_inverse e) w s (by rw [y,F.unimage])
  unfold rootData
  rw [u,v,le_antisymm g b,le_antisymm j d]

omit e in
theorem signature_intrinsic (p : 0<n) (a : Optimal D.A (4*n+4))
    (b : Optimal E.A (4*n+4)) (z : Congruent D.A E.A) (u : D.gap r=1) (v : E.gap h=1) :
    E.rootData h=D.rootData r := by
  obtain ⟨c,F,e⟩ := z
  obtain ⟨l,y⟩ := place_area (D:=D) (E:=E) e r
  have m := (E.unique_gap b).unique (place_gap_one e p a b y u) v
  subst l
  exact place_signature e (D.one_root p a u).1 (E.one_root p b v).1 y

end Hex.Honey.World
