import Patterns.LongPatternAvoid
import Patterns.LongPatternError

/-!
# Uniform comparison with the zero-activity model

The two models share p and the boundary. No lower bound on n is
needed. The hypothesis on the starting cost accounts for the offset
as well as the shifts already made in the recursion.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern

variable {Z V : ℝ} (m : Model Z) (v : Model V) {p M s r a : ℕ}

theorem perturb (hp : 5 ≤ p) (hm : m.p = p) (hv : v.p = p) (hz : v.z = 0)
    (he : m.boundary = v.boundary) (hb : v.boundary ≤ 1)
    (h : 32*(M:ℝ)^2*m.z ≤ p) (hs : s+1 ≤ M) (hr : r ≤ M)
    (ha : a+r*p ≤ M*p) (n : ℕ) :
    Ratio n ((r:ℝ)*price M p m.z) (norm m p n s r a) (norm v p n s r a) := by
  have hy := norm_nonnegative v hv hz n s
  have hd := price_nonnegative M p m.hz
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 =>
      rw [zero m,← zero v p n s a]
      exact Ratio.refl (by simp) (hy 0 a)
    | 1 =>
      rw [one m hm,he,← one v hv]
      exact Ratio.refl (by simpa using hd) (hy 1 a)
    | r+2 =>
      have ha' := ha
      rw [Nat.add_mul,two_mul] at ha'
      have hmean : Ratio n (((r:ℝ)+1)*price M p m.z)
          (step p 0 (norm m p n s (r+1)) a) (norm v p n s (r+2) a) := by
        rw [plain v hv hz,show edge v (r+1) = 0 by simp [edge]]
        apply Ratio.mean le_rfl
        intro i hi
        simpa only [Nat.cast_add,Nat.cast_one] using
          ih (r+1) (by omega) (a:=a+i) (by omega) (by rw [Nat.succ_mul]; omega)
      have hsmall := ih r (by omega) (a:=a+p) (by omega) (by omega)
      have hthree := pair_three v hp hv hz hb n s r a
      have hcomp := compare_pair v (by omega) hv hz hs ha n
      have hratio := Ratio.compare (by positivity) (hy (r+2) a) hthree hcomp.2 hcomp.1
      have hdouble := hsmall.trans_three hratio (mul_nonneg (by positivity) hd) hthree
      have hresult := hmean.mix hdouble (chance_nonnegative m r) (chance_le_one m r)
      have hq := chance_bound m r
      rw [hm] at hq
      rw [two m hm n s r a,Nat.cast_add,Nat.cast_ofNat]
      exact hresult.mono (price_step (by omega) (by omega) m.hz h r (by omega)
        (chance_nonnegative m r) hq) (hy (r+2) a)

theorem quarter (hp : 5 ≤ p) (hm : m.p = p) (hv : v.p = p) (hz : v.z = 0)
    (he : m.boundary = v.boundary) (hb : v.boundary ≤ 1)
    (h : 32*(M:ℝ)^2*m.z ≤ p) (hs : s+1 ≤ M) (hr : r+1 ≤ M)
    (ha : a ≤ 1) (n : ℕ) :
    Ratio n (1/4) (norm m p n s r a) (norm v p n s r a) := by
  have har : a+r*p ≤ M*p := by
    have h' := Nat.mul_le_mul_right p hr
    rw [Nat.succ_mul] at h'
    omega
  exact (perturb m v hp hm hv hz he hb h hs (by omega) har n).mono
    (price_le (by omega) m.hz h r (by omega)) (norm_nonnegative v hv hz n s r a)

end Patterns.Weighted.LongPattern
