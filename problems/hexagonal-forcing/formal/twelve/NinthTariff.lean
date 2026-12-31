import PairCost

/-! An inactive contact and a contact of weight zero must both be
removed, even if they are pins in a state of the central clip. -/
namespace Hex.Honey
open Finset Frontier Charge
open scoped Classical
set_option autoImplicit false
variable {k m n w : ℕ} {D : World} {i : D.Area} {t u : D.Gate} {c : Bool}
variable {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}

def World.Rates (D : World) (i : D.Area) (t u : D.Gate) (n w : ℕ) : Prop :=
  (n:ℤ) ≤ D.target i ∧ t ∈ D.joint i ∧ u ∈ D.joint i ∧ t ≠ u ∧
    (0<w → t ∈ D.zeroPorts i) ∧ (1<w → u ∈ D.zeroPorts i)

def Charge.Prices (n w : ℕ) (L : List Tag) (x y : Fin m × Bool) :=
  x.1 ≠ y.1 ∧ (0<w → ∀ v ∈ L,
    n ≤ pop (omitMask v.b (2^x.1.val)) m ∧
    (1<w ∨ v.a.testBit y.1.val ≠ y.2 →
      n ≤ pop (omitMask (omitMask v.b (2^x.1.val)) (2^y.1.val)) m))

namespace World.Key
variable (K : D.Key i R.rel c)

theorem inactive_missing (d : D.Separated) (h : u ∈ D.joint i)
    {s : D.Block → Bool} {f : Fin m → Bool}
    (e : ∀ x ∈ D.sites i, s x=recolour c (f (K.slot x)))
    (o : f (K.flag u).1 ≠ (K.flag u).2) :
    (K.flag u).1 ∉ (D.paySet i s).image K.slot := by
  have w := (D.near ..).mpr (D.at_joint.mp h).1
  rintro b
  obtain ⟨v,r,m⟩ := mem_image.mp b
  have p : v=u.val := K.inj _ (D.pay_pin r).1 _ w m
  subst v
  have q := ((D.mem_paySet.mp r).2.resolve_left fun v => D.joint_shared h v.1).1
  have a := (D.side_eq d (D.gate u)).mp q
  rw [e _ w] at a
  apply o
  change f (K.slot u.val)=recolour c (D.hue u.val)
  rw [a,recolour_twice]

theorem prices (hk : 3≤k) (a : Optimal D.A k) (r : D.Rates i t u n w)
    (z : ∀ v ∈ L, v.safe R) (law : R.legal) :
    Prices n w L (K.flag t) (K.flag u) := by
  obtain ⟨b,h,l,d,x,y⟩ := r
  refine ⟨fun q => d (K.flag_inj h l q),fun pos v p => ?_⟩
  have sep := D.separated (by omega : 2≤k)
    (show Lower (OrderStates D.le) k from a.2.2.1 ▸ D.firm (witness_iff D.A))
  have good := z _ p
  obtain ⟨s,g,e⟩ := K.fromLocal _ (Tag.order good)
  have cost := D.pay_price hk a i s (fun a _ b _ => g a b)
  have base := K.zero_missing sep (x pos) s
  have H : (D.paySet i s).image K.slot ⊆
      pins R.rel (value m v.a) \ {(K.flag t).1} := fun _ m =>
    mem_sdiff.mpr ⟨K.pay_pin_map g (Tag.order good) e m,fun q => base (mem_singleton.mp q ▸ m)⟩
  have I : n ≤ ((D.paySet i s).image K.slot).card := by
    rw [card_image_of_injOn (fun _ a _ b => K.inj _ (D.pay_pin a).1 _ (D.pay_pin b).1)]
    omega
  constructor
  · rw [← pop_decode,omit_bits,single_set,← Tag.pins_eq good law]
    exact I.trans (card_le_card H)
  intro b
  have off : (K.flag u).1 ∉ (D.paySet i s).image K.slot :=
    b.elim (fun h => K.zero_missing sep (y h) s) (fun h => K.inactive_missing sep l e h)
  rw [← pop_decode,omit_bits,omit_bits,single_set,single_set,← Tag.pins_eq good law]
  exact I.trans (card_le_card fun _ m =>
    mem_sdiff.mpr ⟨H m,fun q => off (mem_singleton.mp q ▸ m)⟩)

end World.Key
end Hex.Honey
