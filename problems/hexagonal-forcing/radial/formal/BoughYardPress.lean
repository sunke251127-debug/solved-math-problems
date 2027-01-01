import RookYardSignal
import BoughRead
import TwigResult

/-! The eight surviving observations on the 11-port base. -/
namespace Hex.Honey.Forests.Yard
open Finset World Grow.Rooms Shores Harbors Shores.Five Radial Radial.RookYard
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

variable {n x y z u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 : ℕ} {R : Multiset ℕ}

theorem calibration (a : u0+1=x) (b : u1+u2+1=y)
    (c : u3+u4+u5+1=(x+y)) (d : u6+u7+1=z) (e : u8+u9+u10+1=(x+z))
    (f : n=total x y z) (t : Gauge) :
    value base.toFinset (notices places [u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10]) t + 11*t {2} =
      chargeRoot (cells n) x y z t + dues [u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10] t := by
  have q := readout (35*u0) (35*u1) (35*u2) (35*u3) (35*u4) (35*u5) (35*u6) (35*u7) (35*u8) (35*u9) (35*u10) t
  change value base.toFinset (notices places [u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10]) t=_ at q
  have r0 : t {24+35*u0,169+35*u1+35*u2+35*u3+35*u4+35*u5+35*u6+35*u7+35*u8+35*u9+35*u10}=twin (cells n) (22+35*(x-1)) t := by
    unfold twin
    rw [show 24+35*u0=2+(22+35*(x-1)) by unfold total at f;omega,
      show 169+35*u1+35*u2+35*u3+35*u4+35*u5+35*u6+35*u7+35*u8+35*u9+35*u10=2+(cells n-(22+35*(x-1))) by unfold total at f;unfold cells;omega]
  have r1 : t {24+35*u1+35*u2,169+35*u0+35*u3+35*u4+35*u5+35*u6+35*u7+35*u8+35*u9+35*u10}=twin (cells n) (22+35*(y-1)) t := by
    unfold twin
    rw [show 24+35*u1+35*u2=2+(22+35*(y-1)) by unfold total at f;omega,
      show 169+35*u0+35*u3+35*u4+35*u5+35*u6+35*u7+35*u8+35*u9+35*u10=2+(cells n-(22+35*(y-1))) by unfold total at f;unfold cells;omega]
  have r2 : t {24+35*u3+35*u4+35*u5,169+35*u0+35*u1+35*u2+35*u6+35*u7+35*u8+35*u9+35*u10}=twin (cells n) (22+35*((x+y)-1)) t := by
    unfold twin
    rw [show 24+35*u3+35*u4+35*u5=2+(22+35*((x+y)-1)) by unfold total at f;omega,
      show 169+35*u0+35*u1+35*u2+35*u6+35*u7+35*u8+35*u9+35*u10=2+(cells n-(22+35*((x+y)-1))) by unfold total at f;unfold cells;omega]
  have r3 : t {24+35*u6+35*u7,169+35*u0+35*u1+35*u2+35*u3+35*u4+35*u5+35*u8+35*u9+35*u10}=twin (cells n) (22+35*(z-1)) t := by
    unfold twin
    rw [show 24+35*u6+35*u7=2+(22+35*(z-1)) by unfold total at f;omega,
      show 169+35*u0+35*u1+35*u2+35*u3+35*u4+35*u5+35*u8+35*u9+35*u10=2+(cells n-(22+35*(z-1))) by unfold total at f;unfold cells;omega]
  have r4 : t {24+35*u8+35*u9+35*u10,169+35*u0+35*u1+35*u2+35*u3+35*u4+35*u5+35*u6+35*u7}=twin (cells n) (22+35*((x+z)-1)) t := by
    unfold twin
    rw [show 24+35*u8+35*u9+35*u10=2+(22+35*((x+z)-1)) by unfold total at f;omega,
      show 169+35*u0+35*u1+35*u2+35*u3+35*u4+35*u5+35*u6+35*u7=2+(cells n-(22+35*((x+z)-1))) by unfold total at f;unfold cells;omega]
  have r5 : t {37+35*u8+35*u9+35*u10,156+35*u0+35*u1+35*u2+35*u3+35*u4+35*u5+35*u6+35*u7}=twin (cells n) (35*(x+z)) t := by
    unfold twin
    rw [show 37+35*u8+35*u9+35*u10=2+(35*(x+z)) by unfold total at f;omega,
      show 156+35*u0+35*u1+35*u2+35*u3+35*u4+35*u5+35*u6+35*u7=2+(cells n-(35*(x+z))) by unfold total at f;unfold cells;omega]
  have r6 : t {72+35*u0+35*u1+35*u2,156+35*u0+35*u3+35*u4+35*u5+35*u6+35*u7+35*u8+35*u9+35*u10,156+35*u1+35*u2+35*u3+35*u4+35*u5+35*u6+35*u7+35*u8+35*u9+35*u10}=tern (cells n) x y t := by
    unfold tern
    rw [show ({72+35*u0+35*u1+35*u2,156+35*u0+35*u3+35*u4+35*u5+35*u6+35*u7+35*u8+35*u9+35*u10,156+35*u1+35*u2+35*u3+35*u4+35*u5+35*u6+35*u7+35*u8+35*u9+35*u10} : Multiset ℕ)={72+35*u0+35*u1+35*u2,156+35*u1+35*u2+35*u3+35*u4+35*u5+35*u6+35*u7+35*u8+35*u9+35*u10,156+35*u0+35*u3+35*u4+35*u5+35*u6+35*u7+35*u8+35*u9+35*u10} from
      congrArg (Multiset.cons (72+35*u0+35*u1+35*u2)) (Multiset.cons_swap (156+35*u0+35*u3+35*u4+35*u5+35*u6+35*u7+35*u8+35*u9+35*u10) (156+35*u1+35*u2+35*u3+35*u4+35*u5+35*u6+35*u7+35*u8+35*u9+35*u10) 0)]
    rw [show 72+35*u0+35*u1+35*u2=2+35*(x+y) by omega,
      show 156+35*u1+35*u2+35*u3+35*u4+35*u5+35*u6+35*u7+35*u8+35*u9+35*u10=2+(cells n-35*x) by unfold total at f;unfold cells;omega,
      show 156+35*u0+35*u3+35*u4+35*u5+35*u6+35*u7+35*u8+35*u9+35*u10=2+(cells n-35*y) by unfold total at f;unfold cells;omega]
  have r7 : t {72+35*u3+35*u4+35*u5+35*u6+35*u7,156+35*u0+35*u1+35*u2+35*u3+35*u4+35*u5+35*u8+35*u9+35*u10,156+35*u0+35*u1+35*u2+35*u6+35*u7+35*u8+35*u9+35*u10}=tern (cells n) (x+y) z t := by
    unfold tern
    rw [show ({72+35*u3+35*u4+35*u5+35*u6+35*u7,156+35*u0+35*u1+35*u2+35*u3+35*u4+35*u5+35*u8+35*u9+35*u10,156+35*u0+35*u1+35*u2+35*u6+35*u7+35*u8+35*u9+35*u10} : Multiset ℕ)={72+35*u3+35*u4+35*u5+35*u6+35*u7,156+35*u0+35*u1+35*u2+35*u6+35*u7+35*u8+35*u9+35*u10,156+35*u0+35*u1+35*u2+35*u3+35*u4+35*u5+35*u8+35*u9+35*u10} from
      congrArg (Multiset.cons (72+35*u3+35*u4+35*u5+35*u6+35*u7)) (Multiset.cons_swap (156+35*u0+35*u1+35*u2+35*u3+35*u4+35*u5+35*u8+35*u9+35*u10) (156+35*u0+35*u1+35*u2+35*u6+35*u7+35*u8+35*u9+35*u10) 0)]
    rw [show 72+35*u3+35*u4+35*u5+35*u6+35*u7=2+35*((x+y)+z) by omega,
      show 156+35*u0+35*u1+35*u2+35*u6+35*u7+35*u8+35*u9+35*u10=2+(cells n-35*(x+y)) by unfold total at f;unfold cells;omega,
      show 156+35*u0+35*u1+35*u2+35*u3+35*u4+35*u5+35*u8+35*u9+35*u10=2+(cells n-35*z) by unfold total at f;unfold cells;omega]
  simp only [dues,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,chargeRoot]
  omega

end Hex.Honey.Forests.Yard
