import RegionKey
import ClipPrice

/-! An intrinsic test on any presentation of the clipped order. It
does not require identifying the same perfect matching in two charts. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {β : Type} {r : β → β → Prop} {c : Bool} {D : World}

def Outermost (r : β → β → Prop) (p : β × Bool) :=
  ∀ y, (if p.2 then r y p.1 else r p.1 y) → y=p.1

def Lit (f : β → Bool) (p : β × Bool) := f p.1=p.2

def Eligible [Fintype β] [DecidableEq β] (r : β → β → Prop) (p : β × Bool) (n : ℕ) :=
  Outermost r p ∧ ∀ f, OrderStates r f → ¬Lit f p → n ≤ ((pins r f).erase p.1).card

namespace World.Key
variable {i : D.Area} {b : D.Block} {t u : D.Gate} (K : D.Key i r c)

noncomputable def flag (t : D.Gate) : β × Bool := (K.slot t.val,recolour c (D.hue t.val))

theorem flag_inj (m : t ∈ D.joint i) (n : u ∈ D.joint i)
    (e : (K.flag t).1=(K.flag u).1) : t=u :=
  Subtype.ext (K.inj _ ((D.near ..).mpr (D.at_joint.mp m).1)
    _ ((D.near ..).mpr (D.at_joint.mp n).1) e)

theorem same_tint : (K.flag t).2=(K.flag u).2 ↔ D.hue t.val=D.hue u.val :=
  recolour_same

theorem flag_end (a : D.Separated) (m : t ∈ D.split.neighbors i) :
    Outermost r (K.flag t) := by
  intro y p
  obtain ⟨b,n,rfl⟩ := K.onto y
  have w := (D.near ..).mpr m
  have l (s) (z : OrderStates D.le s) : s b=D.hue t.val → s t.val=D.hue t.val := by
    obtain ⟨f,g,q⟩ := K.toLocal s z
    change (if recolour c (D.hue t.val) then r (K.slot b) (K.slot t.val)
      else r (K.slot t.val) (K.slot b)) at p
    rw [q b n,q _ w]
    have j (x u d : Bool) : recolour x u=d ↔ u=recolour x d := by
      cases x <;> cases u <;> cases d <;> decide
    rw [j,j]
    cases e : recolour c (D.hue t.val) <;> rw [e] at p
    · intro y
      exact Bool.eq_false_iff.mpr fun h => Bool.noConfusion (y.symm.trans (g _ _ p h))
    exact g _ _ p
  have u : D.view (D.hue t.val) b t.val := by
    cases d : D.hue t.val
    · apply state_detect D.law
      intro f g v
      have y := l f g
      rw [d] at y
      exact Bool.eq_true_of_not_eq_false fun m => Bool.noConfusion ((y m).symm.trans v)
    apply state_detect D.law
    intro f g
    simpa only [d] using l f g
  exact congrArg K.slot (mem_minima.mp (D.hue_side a t) b u)

variable [Fintype β] [DecidableEq β]

theorem pay_pin_map {s : D.Block → Bool} {f : β → Bool} (g : OrderStates D.le s)
    (x : OrderStates r f) (e : ∀ x ∈ D.sites i, s x=recolour c (f (K.slot x))) :
    (D.paySet i s).image K.slot ⊆ pins r f := by
  let P := (D.sites i).filter fun b => K.slot b ∈ pins r f
  have u : D.paySet i s ⊆ P := by
    apply D.pay_observe g
    intro l a b
    obtain ⟨q,w,d⟩ := K.toLocal l a
    have h : q=f := by
      apply (K.law.pin_iff x _).mpr (Subset.refl _) q w
      intro z y
      obtain ⟨t,m,rfl⟩ := K.onto z
      exact (recolour_same (c:=c)).mp ((e _ m).symm.trans
        ((b _ (mem_filter.mpr ⟨m,y⟩)).trans (d _ m)))
    subst q
    exact fun _ m => (e _ m).trans (d _ m).symm
  intro b m
  obtain ⟨_,d,rfl⟩ := mem_image.mp m
  exact (mem_filter.mp (u d)).2

theorem eligible {k n : ℕ} (hk : 3 ≤ k) (a : Optimal D.A k) (m : t ∈ D.joint i)
    (z : (n:ℤ) ≤ D.target i) : Eligible r (K.flag t) n := by
  have d := D.separated (show 2 ≤ k by omega)
    (show Lower (OrderStates D.le) k from a.2.2.1 ▸ D.firm (witness_iff D.A))
  refine ⟨K.flag_end d (D.at_joint.mp m).1,fun f x o => ?_⟩
  obtain ⟨s,g,e⟩ := K.fromLocal f x
  have w := (D.near ..).mpr (D.at_joint.mp m).1
  have y : t.val ∉ D.paySet i s := by
    intro r
    have q := ((D.mem_paySet.mp r).2.resolve_left fun v => D.joint_shared m v.1).1
    have u := (D.side_eq d (D.gate t)).mp q
    rw [e _ w] at u
    apply o
    change f (K.slot t.val)=recolour c (D.hue t.val)
    rw [u,recolour_twice]
  have cnt := D.pay_price hk a i s (fun x _ y _ => g x y)
  have q : (D.paySet i s).image K.slot ⊆ (pins r f).erase (K.flag t).1 := by
    intro b l
    refine mem_erase.mpr ⟨?_,K.pay_pin_map g x e l⟩
    obtain ⟨v,n,rfl⟩ := mem_image.mp l
    exact fun h => y ((K.inj _ (D.pay_pin n).1 _ w h) ▸ n)
  have r := card_le_card q
  rw [card_image_of_injOn (fun _ a _ b => K.inj _ (D.pay_pin a).1 _ (D.pay_pin b).1)] at r
  omega

end World.Key
end Hex.Honey
