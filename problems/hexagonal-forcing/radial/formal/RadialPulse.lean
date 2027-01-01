import RadialProbe
import RookOneA0Signal
import RookProbeSignal

/-! Each extra tile gives six singleton observations and two complementary pairs. Derive the identity for all arm lengths by moving the base forward one tile. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}

def twin (h x : ℕ) (t : Gauge) := t {2+x,2+(h-x)}

noncomputable def portion (n h : ℕ) (t : Gauge) := t {2+35*n}+addition n h t

theorem portion_zero (h : ℕ) (t : Gauge) : portion 0 h t=t {2} := by
  simp [portion,addition]

theorem portion_step (n h : ℕ) (d : 75+35*(n+1)≤h) (t : Gauge) (l : LinearPair t) :
    portion (n+1) h t =
      portion n h t + 6*t {2} + twin h (22+35*n) t + twin h (35*(n+1)) t := by
  obtain ⟨m,rfl⟩ : ∃ m, h=110+35*n+m := Nat.exists_eq_add_of_le (by omega)
  have c := Probe.compare n m t l
  have sw : ({42+m,77+35*n,107+35*n+m} : Multiset ℕ) =
      {77+35*n,42+m,107+35*n+m} := Multiset.cons_swap _ _ _
  rw [RookOneA0.readout,RookProbe.readout,sw,
    show 24+35*(n+1)=59+35*n by omega,
    show 55+35*(n+1)=90+35*n by omega,
    show 42+35*(n+1)=77+35*n by omega,
    show 72+35*(n+1)=107+35*n by omega,
    l (59+35*n) (55+m),l (55+m) (59+35*n)] at c
  unfold portion twin
  rw [show 2+(22+35*n)=24+35*n by omega,
      show 2+(110+35*n+m-(22+35*n))=90+m by omega,
      show 2+35*(n+1)=37+35*n by omega,
      show 2+(110+35*n+m-35*(n+1))=77+m by omega]
  rw [show 2+35*(n+1)=37+35*n by omega] at c
  omega

def pulse (h : ℕ) (t : Gauge) : ℕ → ℕ
  | 0 => t {2}
  | i+1 => pulse h t i + 6*t {2} + twin h (22+35*i) t + twin h (35*(i+1)) t

theorem pulse_exact {h : ℕ} (d : 75+35*n≤h) (t : Gauge) (l : LinearPair t) :
    portion n h t=pulse h t n := by
  induction n with
  | zero => exact portion_zero h t
  | succ n ih => rw [portion_step n h d t l,ih (by omega),pulse]

end Radial
end Hex.Honey
