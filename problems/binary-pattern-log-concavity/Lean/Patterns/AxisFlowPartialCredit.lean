import Patterns.AxisFlowPascalPrice

/-!
# Single-step comparison without a full refund

Keep the gain from every interior offset even when
it pays for only part of the last one. The resulting
factor depends on a total budget for all shifts.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch

variable {Z : ℝ} {p R n i j a b c s d u v h l t M r : ℕ} {X Y L U : ℝ}

def effective (p n s M : ℕ) : ℝ := (p:ℝ)*(1-debit p n s M)

theorem debit_covers (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (ha : Room p R n 0 (a+p)) (hs : s+2 ≤ R) (hb : a+p ≤ M)
    (hn : M+(s+2) < n) (hc : credit p n (s+2) ≤ 1) :
    (1-credit p n (s+2))*tier m p n 0 (a+p/2+1) (s+1) ≤
      2*debit p n (s+2) M*twin m p n a (s+2) p := by
  have ht : (M:ℝ)+(s+2) < n := by exact_mod_cast hn
  have hh := mul_le_mul_of_nonneg_left (midpoint_price m hp hr ha hs hb)
    (sub_nonneg.mpr hc)
  rw [debit,Nat.cast_add,Nat.cast_ofNat,← mul_div_assoc,div_mul_eq_mul_div,
    le_div_iff₀ (by linarith only [ht])]
  linarith only [hh]

theorem partial_single (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (ha : Room p R n 0 (a+p)) (hs : s ≤ R) (hs' : 2 ≤ s) (hb : a+p ≤ M)
    (hn : M+s < n) (hc : credit p n s ≤ 1) :
    effective p n s M*twin m p n a s p ≤ ∑ t ∈ range p, tier m p n 0 (a+t+1) s := by
  obtain ⟨s,rfl⟩ : ∃ j, s=j+2 := ⟨s-2,by omega⟩
  have he : p/2+(p+1)/2=p := by omega
  have h₁ := interior m hp hr ha (by omega : s ≤ R) he (by omega) (by omega)
  have h₂ := last_offset m hp ha (by omega : s+1 ≤ R) he (by omega) (by omega)
  have h₃ := interior_credit (s:=s) (a:=a+p/2+1) m hp (by omega : 0 < n)
    (by omega)
  have h₄ : (∑ t ∈ range p, tier m p n 0 (a+t+1) (s+2)) =
      (∑ t ∈ range (p-1), tier m p n 0 (a+(t+1)) (s+2)) + tier m p n 0 (a+p) (s+2) := by
    have hh := sum_range_succ (fun t => tier m p n 0 (a+(t+1)) (s+2)) (p-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at hh
    simpa only [Nat.add_assoc] using hh
  have h₅ := mul_le_mul_of_nonneg_left (debit_covers m hp hr ha hs hb hn hc)
    (Nat.cast_nonneg (α:=ℝ) p)
  rw [twin] at h₅
  rw [h₄,effective,twin]
  linarith! only [h₁,h₂,h₃,h₅]

end Patterns.Weighted.AxisFlow
