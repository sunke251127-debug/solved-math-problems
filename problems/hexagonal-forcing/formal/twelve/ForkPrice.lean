import PairCost
import TwoMarks

/-! At a third shared site in the inactive state one may omit that site together with both zero-weight sites. -/
namespace Hex.Honey
open Finset Frontier Grow Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {k m n : ℕ} {D : World} {i j r : D.Area} {t u w : D.Gate} {c : Bool}
variable {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}


namespace World.Key
variable (K : D.Key i R.rel c)

theorem triple_cost (hk : 3≤k) (a : Optimal D.A k) (z : (n:ℤ) ≤ D.target i)
    (x : t ∈ D.zeroPorts i) (y : u ∈ D.zeroPorts i) (m₀ : w ∈ D.joint i)
    (v : Tag) (good : v.safe R) (law : R.legal)
    (o : v.a.testBit (K.flag w).1.val ≠ (K.flag w).2) :
    n ≤ pop (omitMask (omitMask (omitMask v.b (2^(K.flag t).1.val))
      (2^(K.flag u).1.val)) (2^(K.flag w).1.val)) m := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have h := D.separated (by omega) l
  obtain ⟨s,g,e⟩ := K.fromLocal _ (Tag.order good)
  have price := D.pay_price hk a i s (fun a _ b _ => g a b)
  have q := K.pay_pin_map g (Tag.order good) e
  have p := K.zero_missing h x s
  have f := K.zero_missing h y s
  have site := (D.near ..).mpr (D.at_joint.mp m₀).1
  have r : (K.flag w).1 ∉ (D.paySet i s).image K.slot := by
    intro a₀
    obtain ⟨d,d₀,r₀⟩ := mem_image.mp a₀
    have eq := K.inj _ (D.pay_pin d₀).1 _ site r₀
    rw [eq] at d₀
    have r := ((D.mem_paySet.mp d₀).2.resolve_left fun v => D.joint_shared m₀ v.1).1
    have q := (D.side_eq h (D.gate w)).mp r
    rw [e _ site] at q
    apply o
    change value m v.a (K.slot w.val)=recolour c (D.hue w.val)
    rw [q,recolour_twice]
  rw [← pop_decode,omit_bits,omit_bits,omit_bits,single_set,single_set,single_set,
    ← Tag.pins_eq good law]
  have b : (D.paySet i s).image K.slot ⊆
      ((pins R.rel (value m v.a) \ {(K.flag t).1}) \ {(K.flag u).1}) \ {(K.flag w).1} := by
    intro j l
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨q l,?_⟩,?_⟩,?_⟩
    · exact fun b => p (mem_singleton.mp b ▸ l)
    · exact fun b => f (mem_singleton.mp b ▸ l)
    exact fun b => r (mem_singleton.mp b ▸ l)
  have d := card_le_card b
  rw [card_image_of_injOn (fun _ a _ b => K.inj _ (D.pay_pin a).1 _ (D.pay_pin b).1)] at d
  omega

end World.Key

end Hex.Honey
