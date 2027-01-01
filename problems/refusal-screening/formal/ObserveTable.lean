import ObserveSize

namespace Screening.Observation
open Finset

variable {ι R : Type}

-- A test succeeds when every compulsory route is hit and every missed
-- optional route has its presence bit set to false.
def blocks (core : R → Prop) (miss : R → Finset ι) (r : R) (x : ι → Bool) :=
  core r ∧ asks (miss r) false x

def identical (core : R → Prop) (miss : R → Finset ι) (cost : R → ℕ)
    (b : ℕ) (x y : ι → Bool) :=
  ∀ r, cost r ≤ b → (blocks core miss r x ↔ blocks core miss r y)

variable {core : R → Prop} {miss : R → Finset ι} {cost : R → ℕ}
  {level : ι → ℕ} {b : ℕ} {x y : ι → Bool}

theorem isolation (r : R) (i : ι) (h : core r) (one : miss r={i}) :
    blocks core miss r x ↔ x i=false := by
  simp [blocks,h,one,asks]

theorem identical_iff
    (need : ∀ r, core r → ∀ i ∈ miss r, level i ≤ cost r)
    (readBit : ∀ i, ∃ r, cost r=level i ∧ core r ∧ miss r={i}) :
    identical core miss cost b x y ↔ ∀ i, level i ≤ b → x i=y i := by
  constructor
  · intro eq i ib
    obtain ⟨r,small,u,v⟩ := readBit i
    have d := eq r (small.le.trans ib)
    rw [isolation r i u v,isolation r i u v] at d
    cases a : x i <;> cases g : y i <;> simp_all
  intro eq r rb
  constructor
  · rintro ⟨a,v⟩
    exact ⟨a,fun i hi => (eq i ((need r a i hi).trans rb)).symm.trans (v i hi)⟩
  rintro ⟨a,v⟩
  exact ⟨a,fun i hi => (eq i ((need r a i hi).trans rb)).trans (v i hi)⟩

theorem first_optional_budget {t B m K : ℕ} (one : 1 ≤ t) (two : 2 ≤ B) (marks : 1 ≤ m)
    (h : K+2=t+B+m) : t-1+(B-2)+2*m=K+(m-1) := by
  omega

theorem pair_optional_budget {K m : ℕ} (one : 1 ≤ K) (marks : 1 ≤ m) :
    K-1+m=K+(m-1) := by
  omega

end Screening.Observation
