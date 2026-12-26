import Patterns.TurningCorners
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Exact local switch counts

Take an upper endpoint at a sufficiently late corner r M. Count
weights in (z, r M], so a tie at z is excluded. This convention
agrees with choosing the shorter minimizing length at a tie.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Joint Axis Filter Topology Set

def cornersIn (g : ℝ → ℝ) (z y : ℝ) :=
  {x ∈ Ioc z y | ¬DifferentiableAt ℝ g x}

variable {t c d z : ℝ} {N M : ℕ} {r : ℕ → ℝ} {g : ℝ → ℝ}

theorem Turn.count {i : ℕ} (ht : Turn N r z i)
    (ha : ∀ n ≥ N, ∀ m > n, r m < r n) (hM : N ≤ M)
    (hd : ∀ x ∈ Ioc t (r M), ¬DifferentiableAt ℝ g x ↔ ∃ n ≥ N, x = r n)
    (hz : t < z) :
    (cornersIn g z (r M)).Finite ∧ (cornersIn g z (r M)).ncard = i - M := by
  let s := (Ico M i : Set ℕ)
  have he : cornersIn g z (r M) = r '' s := by
    ext x
    constructor
    · rintro ⟨⟨hx,hy⟩,hf⟩
      obtain ⟨n,hn,rfl⟩ := (hd x ⟨hz.trans hx,hy⟩).mp hf
      refine ⟨n,⟨le_of_not_gt fun hl => hy.not_gt (ha n hn M hl),?_⟩,rfl⟩
      by_contra! hl
      rcases hl.eq_or_lt with h'|h'
      · rw [← h'] at hx
        exact hx.not_ge ht.lower
      exact hx.not_ge ((ha _ ht.large n h').le.trans ht.lower)
    rintro ⟨n,⟨hm,hn⟩,rfl⟩
    have hy : r n ≤ r M := by
      rcases hm.eq_or_lt with rfl|hl
      · exact le_rfl
      exact (ha M hM n hl).le
    have hu := ht.strict n (hM.trans hm) hn
    exact ⟨⟨hu,hy⟩,(hd _ ⟨hz.trans hu,hy⟩).mpr ⟨n,hM.trans hm,rfl⟩⟩
  have hi : InjOn r s := by
    intro n hn m hm he
    rcases lt_trichotomy n m with hl|hl|hl
    · exact ((ha _ (hM.trans hn.1) m hl).ne' he).elim
    · exact hl
    exact ((ha _ (hM.trans hm.1) n hl).ne he).elim
  rw [he,hi.ncard_image]
  refine ⟨(finite_Ico _ _).image _,?_⟩
  rw [show s = ↑(Finset.Ico M i) by simp [s],ncard_coe_finset,Nat.card_Ico]

theorem Cuts.count (h : Cuts t d N r c) (hM : N ≤ M)
    (hd : ∀ x ∈ Ioc t (r M), ¬DifferentiableAt ℝ g x ↔ ∃ n ≥ N, x = r n)
    (hz : t < z) :
    (cornersIn g z (r M)).Finite ∧ (cornersIn g z (r M)).ncard = bestLength N r z - M :=
  (h.best hz).count h.anti hM hd hz

theorem Cuts.count_near (h : Cuts t d N r c)
    (hd : ∀ᶠ z in 𝓝[>] t, ¬DifferentiableAt ℝ g z ↔ ∃ n ≥ N, z = r n) :
    ∀ᶠ M in atTop, ∀ z > t, (cornersIn g z (r M)).Finite ∧
      (cornersIn g z (r M)).ncard = bestLength N r z - M := by
  obtain ⟨u,hu,hm⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hd
  filter_upwards [h.limit.eventually_lt_const hu,eventually_ge_atTop N] with M hx hM z hz
  exact h.count hM (fun _ he => hm ⟨he.1,he.2.trans_lt hx⟩) hz

variable {P K : ℕ} {e : Center} {a : ℝ} {v w : ℕ → ℝ}

theorem Ladder.count (h : Ladder P K e t a d N v w) :
    ∀ᶠ M in atTop, ∀ z > t, (cornersIn (bestValue e N w) z (w M)).Finite ∧
      (cornersIn (bestValue e N w) z (w M)).ncard = bestLength N w z - M :=
  h.nextCuts.count_near (h.description.mono fun _ hx => hx.2)

theorem Ladder.global_count (h : Ladder P K e t a d N v w) (hk : 1 ≤ K)
    (he : escapes P K t) (hr : RightCover P K t) :
    ∀ᶠ M in atTop, ∀ z > t, (cornersIn (optimum P K) z (w M)).Finite ∧
      (cornersIn (optimum P K) z (w M)).ncard = bestLength N w z - M :=
  h.nextCuts.count_near ((h.global_description hk he hr).mono fun _ hx => hx.2)

end Patterns.Weighted.Turning
