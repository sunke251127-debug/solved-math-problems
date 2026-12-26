import Excess
import Coupling
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {b x y : D.Block} {f g : D.Block → Bool} {c : Bool} {k : ℕ}

theorem white_cost {a b} (n : WhiteFixed D.patch k a b) : k ≤ (D.starts false).card := by
  by_contra! e
  obtain ⟨g,u,v,⟨x,h,t⟩,_⟩ := n ((D.starts false).image D.rep) (card_image_le.trans_lt e)
  obtain ⟨m,y⟩ := D.read u
  obtain ⟨p,i,r⟩ := D.law.dual.ancestor (D.lab x)
  have a := v _ (mem_image_of_mem D.rep i) (D.live_iff.mpr (D.rep_active p))
  have b := m _ _ r ((y _ (D.live_iff.mp h)).trans t)
  exact Bool.false_ne_true (a.symm.trans b)

theorem price_interval {d : ℕ} (hk : d+2 ≤ k) (u : k ≤ forcing D.A)
    (m : 2*k+d ≤ Fintype.card D.Gate) :
    H (k-d)+13*d+D.centres ≤ D.A.card := by
  have a := D.firm (witness_iff D.A)
  obtain ⟨b,c⟩ := D.gates_charge (by omega) a
  by_cases z : 3 ≤ k-d
  · have := (main_result.2.2 (k-d) z).1
    by_cases w : Fintype.card D.Gate < 3*forcing D.A-2
    · specialize c w;omega
    omega
  rw [show k-d=2 by omega,main_result.2.1]
  omega

theorem cap_exact {d : ℕ} (hk : d+2 ≤ k) (sz : D.A.card=H (k-d)+13*d)
    (u : Need D.patch k) (w : WhiteFixed D.patch (k+d) 0 0) :
    forcing D.A=k ∧ (D.starts true).card=k ∧ (D.starts false).card=k+d ∧ D.centres=0 := by
  have fx : k ≤ forcing D.A :=
    low_meaning D.pm D.named u ((witness_iff _ _).mpr le_rfl)
  have a := D.firm (witness_iff D.A)
  have b : forcing D.A ≤ (D.starts true).card := D.law.first_bound a
  have c := D.white_cost w
  have n := D.gate_card (D.separated (by omega) a) true
  rw [Bool.not_true] at n
  have t := D.price_interval hk fx (by omega)
  have h := (D.gates_charge (by omega) a).1
  by_cases z : 3 ≤ k-d
  · have := (main_result.2.2 (k-d) z).2.2.1
    omega
  rw [show k-d=2 by omega,main_result.2.1] at sz
  omega
end Hex.Honey.World
