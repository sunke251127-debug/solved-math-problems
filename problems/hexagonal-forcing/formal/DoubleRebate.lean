import RootCorner

/-! With two odd branches and no other discounts, subtract at most
six sevenths once per active column. The inequality is valid even
on rows that activate both columns. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ} {x y : Branch.Vec}
variable {G U R I : Finset D.Gate} {c : ℕ}

theorem only_baseline (q : K ⊆ D.zeroPorts i) :
    D.baseline i K=∏ t ∈ D.zeroPorts i, (Branch.face true (decide (t ∈ K))).off := by
  unfold baseline
  symm
  refine (prod_congr rfl (g:=fun t => (D.factor i K t).off) ?_).trans (prod_subset (D.zero_sub i) ?_)
  · intro t m
    simp only [factor,m,decide_true]
  intro t _ n
  simp [factor,n,mt (@q t) n,Branch.face,Z,X,e]

theorem two_only (a : D.MiddleRows i) (p : (D.zeroPorts i).card=2)
    (q : K ⊆ D.zeroPorts i) : 140*D.baseline i K ≤ 7*D.cornerSum i K := by
  obtain ⟨t,u,n,h⟩ := card_eq_two.mp p
  let A := D.baseline i K
  let f (t : D.Gate) (s) := if D.activeAt t s then 6*A else 0
  have g (s) (_ : s ∈ D.rows i) :
      7*A ≤ 7*D.corner i K s + f t s + f u s := by
    unfold f A
    rw [D.only_odd q,D.only_baseline q,h,prod_pair n,prod_pair n]
    exact two_rebates _ _ (D.activeAt t s) (D.activeAt u s)
  obtain ⟨e,b,c⟩ := a.2
  have r (v) (m : v ∈ D.zeroPorts i) : (∑ s ∈ D.rows i, f v s) ≤ e*(6*A) := by
    have k : (D.rows i).filter (fun s => D.activeAt v s=true)=D.hot i v := by
      simp only [D.when_active,hot]
    unfold f
    rw [← sum_filter,k,sum_const,nsmul_eq_mul,Nat.cast_id]
    exact Nat.mul_le_mul_right _ (c v (D.zero_sub _ m))
  have bt := r t (by simp [h])
  have bu := r u (by simp [h])
  have z := sum_le_sum g
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,sum_add_distrib,sum_add_distrib,← mul_sum] at z
  have l := Nat.mul_le_mul_right A b
  rw [add_mul,mul_assoc,mul_assoc] at l
  rw [← mul_assoc,mul_comm (D.rows i).card,mul_assoc] at z
  rw [← mul_assoc,mul_comm e,mul_assoc] at bt bu
  change 140*A ≤ 7*∑ s ∈ D.rows i, D.corner i K s
  omega

end Hex.Honey.World
