import Patterns.DimerSignTwo

/-!
# Parameters of three adjacent positive-support scores

The actual degree of the middle binomial is s+1 and the
unmodified tiling length is r. The original length is n,
including any boundary correction. We require excess at
least three only here. Smaller excess has an empty right row.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

structure Frame where
  n : ℕ
  k : ℕ
  r : ℕ
  s : ℕ
  e : ℕ
  m : ℕ
  hk : 1 ≤ k
  hm : 3 ≤ m
  row : k ≤ r ∧ r ≤ k+1
  degree : k ≤ s+1 ∧ s+1 ≤ k+1
  edge : e=0 ∨ (e=1 ∧ s+1=k)
  size : 2*n=2*(s+1)+r+e+m

def Frame.N (p : Frame) := (p.n:ℤ) - p.e

def Frame.slack (p : Frame) := p.N - (p.s+1:ℕ) - ((p.r+1)/2:ℕ)

def Frame.coefficient (p : Frame) (t : ℤ) := detAt p.N p.s p.r p.e t

def Frame.mid (p : Frame) := block p.N (p.s+1) p.r p.e
def Frame.left (p : Frame) := block p.N p.s ((p.r:ℤ)-1) p.e
def Frame.right (p : Frame) := block p.N (p.s+2) ((p.r:ℤ)+1) p.e

theorem Frame.positive (p : Frame) : 1 ≤ p.r := p.hk.trans p.row.1

theorem Frame.slack_pos (p : Frame) : 1 ≤ p.slack := by
  have := p.size
  have := p.hm
  have := p.edge
  unfold slack N
  omega

theorem Frame.slack_bound (p : Frame) : (p.m:ℤ) ≤ 2*(p.slack+1) := by
  have := p.size
  have := p.edge
  unfold slack N
  omega

theorem Frame.odd_slack {p : Frame} {b : ℕ} (hr : p.r=2*b+1) :
    p.slack=p.N-(p.s+1:ℕ)-b-1 := by
  unfold slack
  omega

theorem Frame.even_slack {p : Frame} {b : ℕ} (hr : p.r=2*b) :
    p.slack=p.N-(p.s+1:ℕ)-b := by
  unfold slack
  omega

theorem Frame.mid_nonneg (p : Frame) (i : ℤ) : 0 ≤ p.mid i :=
  block_nonneg _ _ _ _ (by positivity)

theorem Frame.mid_out (p : Frame) {i : ℤ} (hi : (p.r:ℤ) < 2*i) :
    p.mid i = 0 := by
  by_contra h
  unfold Frame.mid at h
  exact hi.not_ge (block_bounds h).2

end Patterns.Weighted.DimerSign
