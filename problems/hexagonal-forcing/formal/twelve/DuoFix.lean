import DuoImage
import DuoRigid

/-! The negative incidence singles out a four-port area and one of its
contacts. This rules out every nonidentity motion at all orders. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

theorem thirteen_hub (hk : 3≤k) (a : Optimal D.A k)
    (q : (D.clip i).card=13) : i ∈ D.hubs := by
  have w := D.region_list hk a.2.2.1 a.2.2.2 i
  have z := (D.clip_card (D.optimal_compact hk a i)).2
  unfold Region.listed at w
  rw [D.atHub]
  constructor <;> omega

theorem keep_hub_area (hk : 3≤k) (a : Optimal D.A k) (x : i ∈ D.hubs)
    {c : Bool} {F : Chart c} (e : D.A=D.A.image F.f)
    (p : t ∈ D.split.neighbors i) (u : placedGate (E:=D) (D:=D) e t=t)
    (y : D.forkHubs t={i}) : i.val=i.val.image F.f := by
  obtain ⟨j,b⟩ := place_area (D:=D) (E:=D) e i
  have l : (D.clip j).card=13 := by
    rw [place_clip_eq e b,card_image_of_injective _ F.inj,(D.clip_counts hk a i).2.1 x]
  have w := place_port e b p
  rw [u] at w
  have z : j ∈ D.forkHubs t := mem_inter.mpr ⟨D.at_area.mpr w,D.thirteen_hub hk a l⟩
  rw [y,mem_singleton] at z
  rwa [z] at b

theorem rigid_at_hub (hk : 3≤k) (a : Optimal D.A k) (x : i ∈ D.hubs)
    {c : Bool} {F : Chart c} (e : D.A=D.A.image F.f)
    (p : t ∈ D.split.neighbors i) (w : i.val=i.val.image F.f)
    (y : D.room t.val=(D.room t.val).image F.f) : ∀ q, F.f q=q := by
  obtain ⟨u,b,d⟩ := D.joint_colours hk a x (!D.hue t.val)
  have g : D.hue t.val≠D.hue u.val := by rw [d];simp
  obtain ⟨_,_,G,_,r,h,_⟩ := D.hub_form hk a x p (D.at_joint.mp b).1 g
  apply marked_hub_unique G F
  · rw [← r]
    exact place_clip_eq e w
  apply (D.sector i).unique_touch (i:=t) (D.optimal_compact hk a i) _ h.1
  obtain ⟨m,q,u,z⟩ := in_contact.mp h.1
  refine in_contact.mpr ⟨?_,F.f q,?_,F.adj z⟩
  · change F.f _ ∈ i.val
    exact w.symm ▸ mem_image_of_mem _ m
  change F.f q ∈ D.room t.val
  exact y.symm ▸ mem_image_of_mem _ u

theorem rigid_loss (T : TrineTables) (hk : 3≤k) (a : Optimal D.A k)
    (n : D.losses.Nonempty) {c : Bool} (F : Chart c) (e : D.A=D.A.image F.f) :
    ∀ q, F.f q=q := by
  obtain ⟨⟨i,t⟩,m⟩ := n
  have z := (D.loss_arity hk a m).1
  obtain ⟨r,p,_⟩ := D.ternary_root hk a z
  obtain ⟨_,_,_,x,_,w⟩ := D.loss_hub T hk a p m
  have y := (D.loss_branch T hk a p m).2.1
  have s : D.forks 3={t} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr z)
    (by rw [w,card_singleton])).symm
  have u : placedGate (E:=D) (D:=D) e t=t := by
    rw [← mem_singleton,← s,D.at_fork,place_count _ hk a a,(D.at_fork 3).mp z]
  have b : t ∈ D.split.neighbors i := D.at_area.mp (D.loss_iff.mp m).1
  have l := D.keep_hub_area hk a x e b u y
  apply D.rigid_at_hub hk a x e b l
  have h : D.room (placedGate (E:=D) (D:=D) e t).val=(D.room t.val).image F.f :=
    place_room e t.val
  rwa [u] at h

end Hex.Honey.World
