import CubeShift

namespace Screening.Cube
open Finset
open scoped symmDiff
variable {U D : V} {A : Family}
def z : ℚ := 81/80
def c : ℚ := z^6 + (z^6)⁻¹
lemma zbig : 1 ≤ z := by norm_num [z]
lemma zpos : 0 < z := by norm_num [z]
lemma cpos : 0 < c := by norm_num [c,z]

theorem sliceBound (s : D ⊆ U) (g : Group U D A) :
    (A.card : ℚ) ≤ z^3 * (c / z^2)^U.card * (z^3)^D.card := by
  have zp := zpos
  have cp := cpos
  obtain ⟨B,hb,bc,ab⟩ := translate s g
  let L := ((z^2)^U.card / (z^3 * (z^3)^D.card))^2
  have tp : 1 ≤ z^12 := one_le_pow₀ zbig
  have se : ∀ x ∈ A, ∀ y ∈ B, L ≤ (z^12)^d x y := by
    intro x hx y hy
    have h := ab x hx y hy
    dsimp [L]
    rw [div_pow,div_le_iff₀ (by positivity),mul_pow,← pow_mul,← pow_mul,
      ← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
    apply pow_le_pow_right₀ zbig
    omega
  have h := separation U (z^12) tp A B g.1 hb L (sq_nonneg _) se
  have eqn : 2 + z^12 + (z^12)⁻¹ = c^2 := by norm_num [c,z]
  rw [eqn,bc,← pow_mul,Nat.mul_comm 2,pow_mul] at h
  have v : ((z^2)^U.card / (z^3 * (z^3)^D.card) * (A.card : ℚ))^2 ≤
      (c^U.card)^2 := by
    rw [mul_pow, sq (A.card : ℚ),← mul_assoc]
    exact h
  have w := le_of_sq_le_sq v (by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at w
  rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [w]

lemma powSet (U : V) (u : ℚ) :
    ∑ D ∈ U.powerset, u^D.card = (1+u)^U.card := by
  simpa using (prod_one_add (f := fun _ : ℕ => u) U).symm

theorem total (U : V) (A : V → Family)
    (g : ∀ D ∈ U.powerset, Group U D (A D)) :
    (∑ D ∈ U.powerset, ((A D).card : ℚ)) ≤ z^3 * (3987/1000 : ℚ)^U.card := by
  have zp := zpos
  have cp := cpos
  calc
    _ ≤ ∑ D ∈ U.powerset, z^3 * (c / z^2)^U.card * (z^3)^D.card :=
      sum_le_sum fun D h => sliceBound (mem_powerset.mp h) (g _ h)
    _ = z^3 * ((c / z^2)*(1+z^3))^U.card := by
      rw [← mul_sum,powSet,mul_pow,mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by norm_num [c,z]) _

theorem farCount (U : V) :
    ((U.powerset.filter (fun x => 2*U.card < 3*x.card)).card : ℚ)
    ≤ (19/10 : ℚ)^U.card := by
  let t : ℚ := 5/4
  have tp : 1 ≤ t := by norm_num [t]
  have pp : 0 < t := by norm_num [t]
  let F := U.powerset.filter (fun x => 2*U.card < 3*x.card)
  have a : (F.card : ℚ) * (t^2)^U.card ≤ (1+t^3)^U.card := by
    calc
      _ = ∑ _ ∈ F, (t^2)^U.card := by simp
      _ ≤ ∑ x ∈ F, (t^3)^x.card := by
        apply sum_le_sum
        intro x hx
        rw [← pow_mul,← pow_mul]
        exact pow_le_pow_right₀ tp (mem_filter.mp hx).2.le
      _ ≤ ∑ x ∈ U.powerset, (t^3)^x.card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)
      _ = _ := powSet U (t^3)
  apply ((le_div_iff₀ (show 0 < (t^2)^U.card by positivity)).mpr a).trans
  rw [← div_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num [t]) _
end Screening.Cube
