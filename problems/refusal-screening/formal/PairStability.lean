import PairCount
namespace Screening.Pairs
open Finset Equiv
variable {α : Type} [LinearOrder α] [Fintype α]
variable {k n j : ℕ} {F : Fam α} {C : Finset α → Finset α}
variable {e : Finset α}

theorem Sys.equalMass (s : Sys F C k n) (h : ∀ e ∈ F, wid C e = n) :
    n.choose k * (missing F C).card + F.card * Fintype.card (Perm α) =
      n.choose k * Fintype.card (Perm α) := by
  have t : (missing F C).card + (used F C).card = Fintype.card (Perm α) := by
    unfold missing
    rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  have q : n.choose k * (used F C).card = F.card * Fintype.card (Perm α) := by
    rw [s.countUsed,mul_sum]
    calc
      _ = ∑ _ ∈ F, Fintype.card (Perm α) := by
        refine sum_congr rfl fun i m => ?_
        simpa only [h i m] using s.sizeCost m
      _ = _ := by simp
  rw [← q,← mul_add,t]

omit [Fintype α] in
theorem whole (C : Finset α → Finset α) (k : ℕ) (e : Finset α) (F : Fam α) :
    gap F C k k e = (e ∪ C e).powersetCard k \ F := by
  ext T
  rw [gap,mem_filter,mem_sdiff]
  refine ⟨fun m => ⟨m.1,m.2.1⟩,fun m => ⟨m.1,m.2,?_⟩⟩
  exact (card_le_card sdiff_subset).trans (mem_powersetCard.mp m.1).2.le

def scale (k : ℕ) := k^k*k.factorial
def stabilityK (k : ℕ) := coeff k k * lossK k * (scale k)^2 + 1

theorem scaleBound (hk : 2 ≤ k) (kn : k ≤ n) : n^k ≤ scale k*n.choose k := by
  have d : n ≤ k*(n+1-k) := by
    have a := Nat.mul_le_mul_right (n-k) (show 1 ≤ k by omega)
    rw [one_mul] at a
    rw [show n+1-k = n-k+1 by omega,mul_add,mul_one];omega
  calc
    _ ≤ (k*(n+1-k))^k := Nat.pow_le_pow_left d k
    _ ≤ k^k*n.descFactorial k := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (n.pow_sub_le_descFactorial k)
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose];unfold scale;ac_rfl

theorem linearNum {a m t M J D : ℕ} (ap : 0 < a) (mp : 0 < M) (np : 0<n)
    (scaleOK : n^k ≤ scale k * a) (ta : t ≤ a)
    (eq : a * J + m*M = a*M)
    (dl : D*M ≤ lossK k*n^(k+1)*J)
    (f : n*(m*t) ≤ coeff k k*D*n^k) :
    t ≤ stabilityK k * (a-m) := by
  have ma : m ≤ a := Nat.le_of_mul_le_mul_right
    ((Nat.le_add_left ..).trans (le_of_eq eq)) mp
  have jm : a*J = M*(a-m) := by
    suffices a*J + m*M = M*(a-m)+m*M from Nat.add_right_cancel this
    rw [eq,mul_comm M (a-m),←add_mul,Nat.sub_add_cancel ma]
  have q : a*m*t ≤ coeff k k * lossK k * (scale k)^2 * (a*a)*(a-m) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos np mp)
    calc
      _ = (n*(m*t))*(a*M) := by ac_rfl
      _ ≤ (coeff k k*D*n^k)*(a*M) := Nat.mul_le_mul_right _ f
      _ = (D*M)*(coeff k k*n^k*a) := by ac_rfl
      _ ≤ (lossK k*n^(k+1)*J)*(coeff k k*n^k*a) := Nat.mul_le_mul_right _ dl
      _ = n*coeff k k*lossK k*(n^k*n^k)*(a*J) := by rw [pow_succ n k];ac_rfl
      _ ≤ n*coeff k k*lossK k*((scale k*a)*(scale k*a))*(a*J) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul scaleOK scaleOK))
      _ = _ := by rw [jm,pow_two];ac_rfl
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos ap ap)
  calc
    _ = a*m*t+a*(a-m)*t := by rw [←add_mul,←mul_add,Nat.add_sub_of_le ma]
    _ ≤ coeff k k * lossK k * (scale k)^2 * (a*a)*(a-m) + a*(a-m)*a :=
         Nat.add_le_add q (Nat.mul_le_mul_left _ ta)
    _ = _ := by
      unfold stabilityK
      conv_rhs => rw [add_mul,one_mul,mul_add]
      congr 1 <;> ac_rfl

/-- Linear stability with a k-dependent coefficient and no additive error. -/
theorem Sys.stability (s : Sys F C k n) (h : ∀ e ∈ F, wid C e = n)
    (hk : 2 ≤ k) (non : F.Nonempty) :
    ∃ e ∈ F, ((e ∪ C e).powersetCard k \ F).card ≤
                stabilityK k * (n.choose k - F.card) := by
  obtain ⟨e,em,least⟩ := F.exists_min_image (fun g => (gap F C k k g).card) non
  have kn := s.widthLow em
  rw [h e em] at kn
  have np : 0<n := by omega
  have g : (gap F C k k e).card ≤ n.choose k := by
    apply (card_filter_le _ _).trans
    rw [card_powersetCard,← h e em];exact le_rfl
  have t : F.card * (gap F C k k e).card ≤ total F C k k := by
    rw [←Nat.nsmul_eq_mul,←sum_const]
    exact sum_le_sum least
  refine ⟨e,em,?_⟩
  rw [← whole C k e F]
  exact linearNum (Nat.choose_pos kn) Fintype.card_pos np (scaleBound hk kn) g
    (s.equalMass h) s.loss ((Nat.mul_le_mul_left _ t).trans (s.walk np k))

end Screening.Pairs
