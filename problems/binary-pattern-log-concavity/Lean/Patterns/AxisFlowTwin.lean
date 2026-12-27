import Patterns.AxisFlowRecover

/-!
# Midpoints for even and odd total delays

Take the arithmetic mean at the two nearest
integer offsets. With this convention a half
step does not introduce a rounding loss.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {p R n i j a b c s d u v h l t : ℕ}

def twin (m : Model Z) (p n a s h : ℕ) :=
  (tier m p n 0 (a+h/2) s + tier m p n 0 (a+(h+1)/2) s)/2

theorem twin_nn (m : Model Z) (hp : 1 ≤ p) (ha : Room p R n 0 (a+h)) (hs : s ≤ R) :
    0 ≤ twin m p n a s h := by
  unfold twin
  exact div_nonneg (add_nonneg
    (tier_pos m hp (ha.earlier (by omega : a+h/2 ≤ a+h)) (show s ≤ 2*R by omega)).le
    (tier_pos m hp (ha.earlier (by omega : a+(h+1)/2 ≤ a+h)) (show s ≤ 2*R by omega)).le)
    (by norm_num)

theorem twin_single (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (hb : Room p R n 0 (a+p)) (hs : s ≤ R) (hc : Compensated p n s) :
    (p:ℝ)*twin m p n a s p ≤ ∑ t ∈ range p, tier m p n 0 (a+t+1) s := by
  have hn := room_pos (by omega : 1 ≤ p) hr hb
  have hl : 2 ≤ s := by
    by_contra! hh
    unfold Compensated at hc
    rw [show s-1=0 by omega,zero_mul,zero_mul] at hc
    omega
  obtain ⟨s,rfl⟩ : ∃ j, s=j+2 := ⟨s-2,by omega⟩
  have he : p/2+(p+1)/2=p := by omega
  have h₁ := interior m hp hr hb (by omega : s ≤ R) he (by omega) (by omega)
  have h₂ := last_offset m hp hb (by omega : s+1 ≤ R) he (by omega) (by omega)
  have h₃ := endpoint_paid m hp hc (hb.earlier (by omega : a+p/2+1+1 ≤ a+p))
  have h₄ : (∑ t ∈ range p, tier m p n 0 (a+t+1) (s+2)) =
      (∑ t ∈ range (p-1), tier m p n 0 (a+(t+1)) (s+2)) + tier m p n 0 (a+p) (s+2) := by
    have hh := sum_range_succ (fun t => tier m p n 0 (a+(t+1)) (s+2)) (p-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at hh
    simpa only [Nat.add_assoc] using hh
  rw [h₄,twin]
  linarith! only [h₁,h₂,h₃]

end Patterns.Weighted.AxisFlow
