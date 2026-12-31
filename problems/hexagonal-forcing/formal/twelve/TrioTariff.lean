import NinthDesk

/-! Necessary pin tests for a clipped centre with three neighbours. The first socket can either be neutral or contribute only in its active state. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Frontier Charge
variable {k m n : ℕ} {D : World} {i : D.Area} {t u w : D.Gate} {c b : Bool}
  {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}

structure World.TripleRate (D : World) (i : D.Area) (t u w : D.Gate) (k : ℕ) (b : Bool) : Prop where
  floor : (k:ℤ) ≤ D.target i
  first : t ∈ D.joint i
  silent : b=true → t ∈ D.zeroPorts i
  second : u ∈ D.zeroPorts i
  third : w ∈ D.zeroPorts i
  ne12 : t≠u
  ne13 : t≠w
  ne23 : u≠w

def Charge.Price3 (n : ℕ) (b : Bool) (L : List Tag) (x y z : Fin m × Bool) :=
  x.1≠y.1 ∧ x.1≠z.1 ∧ FreePair n L y z ∧
  ∀ v ∈ L, b=true ∨ v.a.testBit x.1.val ≠ x.2 →
    n ≤ pop (omitMask (omitMask (omitMask v.b (2^y.1.val)) (2^z.1.val)) (2^x.1.val)) m

instance (x y z : Fin m × Bool) : Decidable (Price3 n b L x y z) := by
  unfold Price3 FreePair
  infer_instance

theorem Charge.Pruned.triple (v : Pruned R 0 L P) (K : D.Key i R.rel c)
    (hk : 3≤k) (a : Optimal D.A k) (h : D.TripleRate i t u w n b) :
    K.flag t ∈ P ∧ K.flag u ∈ P ∧ K.flag w ∈ P ∧
    Price3 n b L (K.flag t) (K.flag u) (K.flag w) := by
  have h₂ := (mem_filter.mp h.second).1
  have h₃ := (mem_filter.mp h.third).1
  have hn := h.floor
  have h0 : ((0:ℕ):ℤ)≤D.target i := by omega
  have f : FreePair n L (K.flag u) (K.flag w) :=
    ⟨fun e => h.ne23 (K.flag_inj h₂ h₃ e),fun z p =>
      K.pair_cost hk a h.floor h.second h.third z (v.rows z p) v.legal⟩
  refine ⟨v.keep (K.eligible hk a h.first h0),v.keep (K.eligible hk a h₂ h0),
    v.keep (K.eligible hk a h₃ h0),
    fun e => h.ne12 (K.flag_inj h.first h₂ e),fun e => h.ne13 (K.flag_inj h.first h₃ e),
    f,?_⟩
  intro z p x
  have sep := D.separated (by omega : 2≤k)
    (show Lower (OrderStates D.le) k from a.2.2.1 ▸ D.firm (witness_iff D.A))
  have good := v.rows z p
  obtain ⟨s,g,e⟩ := K.fromLocal _ (Tag.order good)
  have cost := D.pay_price hk a i s (fun a _ b _ => g a b)
  have I : n ≤ ((D.paySet i s).image K.slot).card := by
    rw [card_image_of_injOn (fun _ a _ b => K.inj _ (D.pay_pin a).1 _ (D.pay_pin b).1)]
    omega
  have off : (K.flag t).1 ∉ (D.paySet i s).image K.slot :=
    x.elim (fun r => K.zero_missing sep (h.silent r) s)
      (fun r => K.inactive_missing sep h.first e r)
  rw [← pop_decode,omit_bits,omit_bits,omit_bits,single_set,single_set,single_set,
    ← Tag.pins_eq good v.legal]
  apply I.trans
  apply card_le_card
  intro j m
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨K.pay_pin_map g (Tag.order good) e m,
    fun q => K.zero_missing sep h.second s (mem_singleton.mp q ▸ m)⟩,
    fun q => K.zero_missing sep h.third s (mem_singleton.mp q ▸ m)⟩,
    fun q => off (mem_singleton.mp q ▸ m)⟩

end Hex.Honey
