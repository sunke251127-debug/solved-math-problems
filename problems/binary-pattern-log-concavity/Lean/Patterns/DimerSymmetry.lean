import Patterns.DimerPotential

/-! Symmetric averaging about a fixed integral delay. Reflecting both
bounded legs pairs an insertion with one on the opposite side of the centre. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

variable {Z Y : Coeffs}

private theorem mirror_side (ho : Z 0=0) (hn : ∀ i, 0 ≤ Z i)
    (hp : ∀ d, Precedes (mirror Z d) Z) {i j b u v : ℕ}
    (hij : i ≤ j) (hs : u+v=2*b) (hu : u ≤ b) :
    (Z (j-u)+Z (j-v))*Z (i-b) ≤ (Z (i-u)+Z (i-v))*Z (j-b) := by
  by_cases ha : b ≤ i
  · have h := hp (b-u) (i-b) (j-b) (by omega)
    unfold mirror at h
    rw [show j-b-(b-u)=j-v by omega,show j-b+(b-u)=j-u by omega,
        show i-b-(b-u)=i-v by omega,show i-b+(b-u)=i-u by omega] at h
    rwa [add_comm (Z (j-v)),add_comm (Z (i-v))] at h
  rw [Nat.sub_eq_zero_of_le (by omega : i ≤ b),ho,mul_zero]
  exact mul_nonneg (add_nonneg (hn _) (hn _)) (hn _)

theorem mirror_at (ho : Z 0=0) (hn : ∀ i, 0 ≤ Z i)
    (hp : ∀ d, Precedes (mirror Z d) Z) {i j b u v : ℕ}
    (hij : i ≤ j) (hs : u+v=2*b) :
    (Z (j-u)+Z (j-v))*Z (i-b) ≤ (Z (i-u)+Z (i-v))*Z (j-b) := by
  by_cases hu : u ≤ b
  · exact mirror_side ho hn hp hij hs hu
  rw [add_comm (Z (j-u)),add_comm (Z (i-u))]
  exact mirror_side ho hn hp hij (by omega) (by omega)

theorem symmetric_sum {α : Type*} (s : Finset α) (w : α → ℝ) (u : α → ℕ)
    (b : ℕ) (hw : ∀ a ∈ s, 0 ≤ w a) (hu : ∀ a ∈ s, u a ≤ 2*b)
    (ho : Z 0=0) (hm : Monotone Z) (hs : Precedes (mirror Z 1) Z) :
    Precedes (fun n => ∑ a ∈ s, w a*(Z (n-u a)+Z (n-(2*b-u a)))) (delay Z b) := by
  have hn : ∀ i, 0 ≤ Z i := fun i => ho ▸ hm (Nat.zero_le i)
  intro i j hij
  simp only [delay,sum_mul,mul_assoc]
  refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
    (mirror_at ho hn ((mirror_iff ho hm).mpr hs) hij ?_) (hw a ha)
  exact Nat.add_sub_of_le (hu a ha)

end Patterns.Weighted.Dimer
