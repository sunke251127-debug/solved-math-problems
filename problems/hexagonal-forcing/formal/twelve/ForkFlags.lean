import ForkPrice

/-! An exhaustive test of a long branch and two plain leaves. It also handles a nonoptimal 22-cell local tile. -/
namespace Hex.Honey
open Finset Frontier Grow Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {k m n : ℕ} {D : World} {i j r : D.Area} {t u w : D.Gate} {c : Bool}
variable {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}


namespace Charge

def FreeTriple (n : ℕ) (L : List Tag) (z x y : Fin m × Bool) :=
  z.1 ≠ x.1 ∧ z.1 ≠ y.1 ∧ FreePair n L x y ∧
  ∀ v ∈ L, v.a.testBit z.1.val ≠ z.2 →
    n ≤ pop (omitMask (omitMask (omitMask v.b (2^x.1.val)) (2^y.1.val)) (2^z.1.val)) m

theorem Menu.free_triple (b : Menu R 0 L P) (K : D.Key i R.rel c)
    (hk : 3≤k) (a : Optimal D.A k) (h : (n:ℤ)≤D.target i)
    (z : w ∈ D.joint i) (x : t ∈ D.zeroPorts i) (y : u ∈ D.zeroPorts i)
    (l : w≠t) (r : w≠u) (d : t≠u) :
    K.flag w ∈ P ∧ K.flag t ∈ P ∧ K.flag u ∈ P ∧
    FreeTriple n L (K.flag w) (K.flag t) (K.flag u) := by
  obtain ⟨ix,iy,f⟩ := b.free_pair K hk a h x y d
  refine ⟨b.flag K hk a (by omega) z,ix,iy,
    fun e => l (K.flag_inj z (mem_filter.mp x).1 e),
    fun e => r (K.flag_inj z (mem_filter.mp y).1 e),f,?_⟩
  exact fun v m => K.triple_cost hk a h x y z v (b.rows.ok v m) b.legal

end Charge

end Hex.Honey
