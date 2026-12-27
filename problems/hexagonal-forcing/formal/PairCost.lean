import MarkedClip
import RootTables

/-! A shared terminal of weight zero cannot pay for a private pin,
even in its active state. Both such terminals may be omitted at once. -/
namespace Hex.Honey
open Finset Frontier Charge
open scoped Classical
variable {k m n : ℕ} {D : World} {i : D.Area} {t u : D.Gate} {c : Bool}
variable {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}

namespace World.Key
variable (K : D.Key i R.rel c)

theorem zero_missing (s : D.Separated) (x : t ∈ D.zeroPorts i) (g : D.Block → Bool) :
    (K.flag t).1 ∉ (D.paySet i g).image K.slot := by
  obtain ⟨h,b⟩ := mem_filter.mp x
  intro m
  obtain ⟨v,w,e⟩ := mem_image.mp m
  have y := K.inj v (D.pay_pin w).1 _ ((D.near ..).mpr (D.at_joint.mp h).1) e
  subst v
  obtain ⟨p,q⟩ := (D.mem_paySet.mp w).2.resolve_left (fun v => D.joint_shared h v.1)
  have z := (D.side_eq s (D.gate t)).mp p
  rw [← z] at q
  exact (ne_of_lt q) b.symm

theorem pair_cost (hk : 3≤k) (a : Optimal D.A k) (z : (n:ℤ) ≤ D.target i)
    (x : t ∈ D.zeroPorts i) (y : u ∈ D.zeroPorts i)
    (v : Tag) (good : v.safe R) (law : R.legal) :
    n ≤ pop (omitMask (omitMask v.b (2^(K.flag t).1.val)) (2^(K.flag u).1.val)) m := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have h := D.separated (by omega) l
  obtain ⟨s,g,e⟩ := K.fromLocal _ (Tag.order good)
  have w := D.pay_price hk a i s (fun a _ b _ => g a b)
  have q := K.pay_pin_map g (Tag.order good) e
  have p := K.zero_missing h x s
  have r := K.zero_missing h y s
  rw [← pop_decode,omit_bits,omit_bits,single_set,single_set,← Tag.pins_eq good law]
  have b : (D.paySet i s).image K.slot ⊆
      (pins R.rel (value m v.a) \ {(K.flag t).1}) \ {(K.flag u).1} := by
    intro j f
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨q f,?_⟩,?_⟩
    · exact fun b => p (mem_singleton.mp b ▸ f)
    exact fun b => r (mem_singleton.mp b ▸ f)
  have d := card_le_card b
  rw [card_image_of_injOn (fun _ a _ b => K.inj _ (D.pay_pin a).1 _ (D.pay_pin b).1)] at d
  omega

end World.Key

def Charge.FreePair (n : ℕ) (L : List Tag) (x y : Fin m × Bool) :=
  x.1 ≠ y.1 ∧ ∀ v ∈ L, n ≤ pop (omitMask (omitMask v.b (2^x.1.val)) (2^y.1.val)) m

theorem Charge.Menu.free_pair (b : Menu R 0 L P) (K : D.Key i R.rel c)
    (hk : 3≤k) (a : Optimal D.A k) (h : (n:ℤ)≤D.target i)
    (x : t ∈ D.zeroPorts i) (y : u ∈ D.zeroPorts i) (d : t ≠ u) :
    K.flag t ∈ P ∧ K.flag u ∈ P ∧ FreePair n L (K.flag t) (K.flag u) := by
  have g := (mem_filter.mp x).1
  have w := (mem_filter.mp y).1
  exact ⟨b.flag K hk a (by omega) g,b.flag K hk a (by omega) w,
    fun z => d (K.flag_inj g w z),fun v m => K.pair_cost hk a h x y v (b.rows.ok v m) b.legal⟩

end Hex.Honey
