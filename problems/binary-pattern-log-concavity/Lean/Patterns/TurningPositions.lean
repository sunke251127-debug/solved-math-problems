import Patterns.TurningLaw

/-!
# Integer positions selected by strict or weak tests

Strict thresholding locates the shortest failure. Weak thresholding
selects the shorter minimizer in a tie. Both positions satisfy the
same pair of non-strict inequalities for estimating their growth.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Set Filter Topology

structure Bracket (N : ℕ) (r : ℕ → ℝ) (z : ℝ) (n : ℕ) : Prop where
  large : N ≤ n
  lower : r n ≤ z
  upper : ∀ m ≥ N, m < n → z ≤ r m

structure Hit (N : ℕ) (r : ℕ → ℝ) (z : ℝ) (n : ℕ) : Prop extends Bracket N r z n where
  strict : r n < z

structure Turn (N : ℕ) (r : ℕ → ℝ) (z : ℝ) (n : ℕ) : Prop extends Bracket N r z n where
  strict : ∀ m ≥ N, m < n → z < r m

variable {t d b z : ℝ} {N n m : ℕ} {r : ℕ → ℝ}

theorem Hit.unique (h : Hit N r z n) (h' : Hit N r z m) : n = m :=
  le_antisymm (le_of_not_gt fun hl => h'.strict.not_ge (h.upper m h'.large hl))
    (le_of_not_gt fun hl => h.strict.not_ge (h'.upper n h.large hl))

theorem Turn.unique (h : Turn N r z n) (h' : Turn N r z m) : n = m :=
  le_antisymm (le_of_not_gt fun hl => h'.lower.not_gt (h.strict m h'.large hl))
    (le_of_not_gt fun hl => h.lower.not_gt (h'.strict n h.large hl))

namespace Cuts

theorem hit (h : Cuts t d N r b) (hz : t < z) : ∃! n, Hit N r z n := by
  classical
  have hx : ∃ n ≥ N, r n < z :=
    ((eventually_ge_atTop N).and (h.limit.eventually_lt_const hz)).exists
  obtain ⟨hn,he⟩ := Nat.find_spec hx
  have hh : Hit N r z (Nat.find hx) :=
    ⟨⟨hn,he.le,fun _ hm hl => le_of_not_gt fun he' =>
      Nat.find_min hx hl ⟨hm,he'⟩⟩,he⟩
  exact ⟨_,hh,fun _ h' => h'.unique hh⟩

theorem turn (h : Cuts t d N r b) (hz : t < z) : ∃! n, Turn N r z n := by
  classical
  have hx : ∃ n ≥ N, r n ≤ z :=
    ((eventually_ge_atTop N).and ((h.limit.eventually_lt_const hz).mono (fun _ hx => hx.le))).exists
  obtain ⟨hn,he⟩ := Nat.find_spec hx
  have hs : ∀ m ≥ N, m < Nat.find hx → z < r m :=
    fun _ hm hl => lt_of_not_ge fun he' => Nat.find_min hx hl ⟨hm,he'⟩
  have hh : Turn N r z (Nat.find hx) :=
    ⟨⟨hn,he,fun m hm hl => (hs m hm hl).le⟩,hs⟩
  exact ⟨_,hh,fun _ h' => h'.unique hh⟩

theorem tie (h : Cuts t d N r b) (hn : N ≤ n) : Turn N r (r n) n :=
  ⟨⟨hn,le_rfl,fun m hm hl => (h.anti m hm n hl).le⟩,fun m hm hl => h.anti m hm n hl⟩

theorem between (h : Cuts t d N r b) (hn : N ≤ n) (hz : z ∈ Ico (r (n+1)) (r n)) :
    Turn N r z (n+1) := by
  have hs (m : ℕ) (hm : N ≤ m) (hl : m < n+1) : z < r m := by
    rcases (Nat.le_of_lt_succ hl).eq_or_lt with rfl|hlt
    · exact hz.2
    exact hz.2.trans (h.anti m hm n hlt)
  exact ⟨⟨by omega,hz.1,fun m hm hl => (hs m hm hl).le⟩,hs⟩

theorem hit_at (h : Cuts t d N r b) (hn : N ≤ n) : Hit N r (r n) (n+1) := by
  have hl := h.anti n hn (n+1) (by omega)
  refine ⟨⟨by omega,hl.le,?_⟩,hl⟩
  intro m hm hm'
  rcases (Nat.le_of_lt_succ hm').eq_or_lt with rfl|hlt
  · exact le_rfl
  exact (h.anti m hm n hlt).le

end Cuts
end Patterns.Weighted.Turning
