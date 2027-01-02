import Patterns.AxisFlowReserve

/-!
# Inductive bounds for one tiling index

The two assertions use the same reserve. The second
assertion for slot i provides the required core estimates
for i+1 as well as the two end bounds for its mean.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p R n i a b s d : ℕ}

def Core (m : Model Z) (p R n i : ℕ) : Prop :=
  ∀ ⦃a s⦄, Room p R n i a → s ≤ R →
    (R:ℝ)*(2*p-1) ≤ freeMean (tier m p n i a) s ∧
    0 ≤ spread (tier m p n i a) s ∧
    spread (tier m p n i a) s ≤ (i:ℝ)*p^2/4

def Extension (m : Model Z) (p R n i : ℕ) : Prop :=
  ∀ ⦃a s⦄, Room p R n (i+1) a → s ≤ R →
    Panel s (freeMean (tier m p n i (a+p)) s) (freeMean (tier m p n i a) s)
      (((i:ℝ)+1)*p^2/4) (tier m p n (i+1) a)

theorem empty_mean (m : Model Z) (hp : 1 ≤ p) (h : Room p R n 0 a) (hs : s ≤ 2*R) :
    freeMean (tier m p n 0 a) s = ((n-a:ℕ):ℝ)-s := by
  have he := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq (n-a) s)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub (hs.trans (h.reserve hp))] at he
  rw [freeMean,div_eq_iff (tier_pos m hp h hs).ne',firstMoment,
    tier_zero m p n a _ h.le,tier_zero m p n a _ h.le]
  linarith only [he]

theorem core_zero (m : Model Z) (hp : 1 ≤ p) (hr : 1 ≤ R) (n : ℕ) :
    Core m p R n 0 := by
  intro a s h hs
  have hu : 2*R*p ≤ n-a := by
    unfold Room at h
    simp only [zero_add] at h
    omega
  have hv : (2:ℝ)*R*p ≤ ((n-a:ℕ):ℝ) := by exact_mod_cast hu
  have ht : (s:ℝ) ≤ R := by exact_mod_cast hs
  rw [spread,empty_mean m hp h (show s ≤ 2*R by omega),
    empty_mean m hp h (show s+1 ≤ 2*R by omega),Nat.cast_add,Nat.cast_one,Nat.cast_zero]
  constructor
  · linarith only [hv,ht]
  constructor <;> apply le_of_eq <;> ring

theorem Extension.bounds (h : Extension m p R n i) (hp : 1 ≤ p)
    (ha : Room p R n (i+1) a) (hs : s ≤ R) :
    freeMean (tier m p n i (a+p)) s ≤ freeMean (tier m p n (i+1) a) s ∧
    freeMean (tier m p n (i+1) a) s ≤ freeMean (tier m p n i a) s :=
  (h ha hs).mean (tier_pos m hp ha (by omega))

theorem Core.next (h : Core m p R n i) (he : Extension m p R n i)
    (hp : 1 ≤ p) (hr : 1 ≤ R) : Core m p R n (i+1) := by
  intro a s ha hs
  refine ⟨(h (ha.step le_rfl) hs).1.trans (he.bounds hp ha hs).1,?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  exact (he ha hs).variance (tier_pos m hp ha (by omega)) (tier_pos m hp ha (by omega))

end Patterns.Weighted.AxisFlow
