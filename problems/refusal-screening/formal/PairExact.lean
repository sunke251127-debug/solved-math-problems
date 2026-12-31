import PairSharp

namespace Screening.Pairs
open Finset

/-- Exactness over all finite labelled ground sets. -/
def Extreme (k n M : ℕ) : Prop :=
  (∀ (b : ℕ) (F : Fam (Fin b)) (C : Finset (Fin b) → Finset (Fin b)),
     Sys F C k n → (F.biUnion fun e => e ∪ C e).card ≤ M) ∧
  ∃ (F : Fam (Fin M)) (C : Finset (Fin M) → Finset (Fin M)),
     Sys F C k n ∧ (∀ e ∈ F, (C e).card = n-k) ∧
       (F.biUnion fun e => e ∪ C e).card = M

theorem exactGround (k n : ℕ) (hk : 2 ≤ k) (en : 4*k ≤ n) (nn : 16 ≤ n)
    (z : limit k ≤ n) :
    ∃ h, k ≤ h ∧ h ≤ n ∧ Major k n (h+(n-h)*h.choose k) ∧
      Extreme k n (h+(n-h)*h.choose k) := by
  let I := (range (n+1)).filter fun i => k ≤ i
  have mem : ∀ x, x ∈ I ↔ k ≤ x ∧ x ≤ n := by
    intro x; simp [I,Nat.lt_succ_iff,and_comm]
  have p : I.Nonempty := ⟨n,(mem n).mpr ⟨by omega,le_rfl⟩⟩
  obtain ⟨h,hm,u⟩ := I.exists_max_image (fun i => i+(n-i)*i.choose k) p
  obtain ⟨l,r⟩ := (mem h).mp hm
  have M : Major k n (h+(n-h)*h.choose k) :=
    fun x a b => u x ((mem x).mpr ⟨a,b⟩)
  exact ⟨h,l,r,M,fun _ _ _ s => s.ground M hk en nn z,construct l r⟩
end Screening.Pairs
