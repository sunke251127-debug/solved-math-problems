import TripleBound
import Mathlib.Data.Finset.Lattice.Fold

/-! A finite comparison with an explicit construction value. All maxima
are taken over integer parameters. We retain the support of an actual
critical subfamily on the right, without appealing to a conjecture. -/
namespace Screening.Hits
open Finset Screening.Pairs Screening.Plane

def groupValue (K t m : ℕ) := (K+2-m) + m * capacity t (K-m)

def profile (K t : ℕ) := (range (K-t+1)).sup (fun j => groupValue K t (j+1))

def base (t : ℕ) := t+1 + capacity t (t-1)

theorem base_two {t : ℕ} (ht : 0<t) : 2 * base t = (t+1)*(t+2) := by
  have a := triangle (b:=t-1) (t:=t) (by omega)
  rw [show t-1+2=t+1 by omega, Nat.sub_add_cancel (by omega)] at a
  unfold base
  nlinarith

theorem below_profile {K t m : ℕ} (l : 1≤m) (h : m≤K-t+1) :
    groupValue K t m ≤ profile K t := by
  have p : m-1 ∈ range (K-t+1) := mem_range.mpr (by omega)
  have a := Finset.le_sup (f:=fun j => groupValue K t (j+1)) p
  dsimp only at a
  rw [Nat.sub_add_cancel l] at a
  exact a

theorem profile_base {K t : ℕ} (ht : 0<t) (top : t≤K) : base t ≤ profile K t := by
  apply le_trans _ (below_profile (m:=1) le_rfl (by omega))
  unfold groupValue base
  rw [one_mul]
  exact Nat.add_le_add (by omega) (capacity_mono _ (by omega))

/-- Compare the mark statistic at m directly with construction m+1.
The missing first layer costs at most mt. -/
theorem compare_next {K t m : ℕ} (ht : 0<t) (cap : m≤K-t) (top : t≤K) :
    base t + m * capacity t (K-m) ≤ profile K t + m*t := by
  have hd : t-1 ≤ K-(m+1) := by omega
  have q : capacity t (K-m) ≤ capacity t (K-(m+1)) + t := by
    rw [show K-m=K-(m+1)+1 by omega,capacity_step]
    exact Nat.add_le_add_left (min_le_right _ _) _
  have step := below_profile (K:=K) (t:=t) (m:=m+1) (by omega) (by omega)
  have a := Nat.mul_le_mul_left m q
  rw [mul_add] at a
  unfold groupValue at step
  rw [add_mul,one_mul] at step
  have d := capacity_mono t hd
  unfold base
  omega

/-- Finite, rank-three error estimate with no external critical result:
the excess over the core construction is at most the corresponding
excess at K=t, plus twice the cover size times the slack. -/
theorem rank_three_error {α : Type} [LinearOrder α] [Fintype α]
    {H : Fam α} {T : Finset α} {K : ℕ} (r : Ranked H 3) (q : Minimum H T)
    (ht : 0 < T.card) (top : T.card ≤ K) :
    ∃ F ⊆ H, Critical F T.card ∧
      (unionMin H K).card + base T.card ≤
      (supp F).card + profile K T.card + 2*T.card*(K-T.card) := by
  let M := profile K T.card + T.card*(K-T.card) - base T.card
  have env : ∀ m : ℕ, 1≤m → m≤K-T.card → m * capacity T.card (K-m) ≤ M := by
    intro m _ cap
    have p := compare_next ht cap top
    have a := Nat.mul_le_mul_left T.card cap
    rw [mul_comm m T.card] at p
    unfold M
    omega
  obtain ⟨F,p,c,ub⟩ := rank_three r q ht top env
  refine ⟨F,p,c,?_⟩
  have a := profile_base ht top
  unfold M at ub
  rw [mul_assoc]
  omega

end Screening.Hits
