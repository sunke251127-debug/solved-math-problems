import DuoResult
import DuoChiral

/-! Count the order-ten negative classes with rotations allowed
and with the two mirror images kept separate. -/
namespace Hex.Honey.Grow.SignedList
set_option autoImplicit false

theorem directed : DirectCount NegativeTen 3900 := negative_ten_direct count

theorem directed_iff (n : ℕ) : DirectCount NegativeTen n ↔ n=3900 :=
  ⟨fun t => t.unique directed,fun e => e.symm ▸ directed⟩

end Hex.Honey.Grow.SignedList
