import Exact
import Boundary

/-! User-facing statement with literal exterior paths and minimization of
the size of a forcing vertex set. Existence of this minimum does not need
a matching, connectedness or an Euler condition. -/
namespace Hex.Honey
open Finset
open scoped Classical

theorem some_maximum (A : Finset Pt) : ∃ X, Maximum (· ∈ A) X := by
  let T := (verts A).powerset.filter (Independent (· ∈ A))
  have mem (X : Finset V) : X ∈ T ↔ Independent (· ∈ A) X :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr
      ⟨mem_powerset.mpr (fun v m => (live_repr _ _).mpr (h.1 v m)),h⟩⟩
  have z : ∅ ∈ T := (mem _).mpr (by simp [Independent])
  obtain ⟨X,m,u⟩ := exists_max_image T Finset.card ⟨∅,z⟩
  exact ⟨X,(mem _).mp m,fun Y hy => u Y ((mem _).mpr hy)⟩

theorem some_witness (A : Finset Pt) : ∃ k, Witness (· ∈ A) k := by
  obtain ⟨X,m⟩ := some_maximum A
  exact ⟨_,X,X,m,Subset.rfl,le_refl X.card,
    fun Y u sub => (eq_of_subset_of_card_le sub (m.2 Y u.1)).symm⟩

noncomputable def forcing (A : Finset Pt) := Nat.find (some_witness A)

theorem witness_iff (A : Finset Pt) (n : ℕ) : Witness (· ∈ A) n ↔ forcing A ≤ n := by
  refine ⟨Nat.find_min' (some_witness A),fun h => ?_⟩
  obtain ⟨X,S,m,t,c,u⟩ := Nat.find_spec (some_witness A)
  exact ⟨X,S,m,t,c.trans h,u⟩

theorem forcing_minimum (A : Finset Pt) :
    ∃ X S, Maximum (· ∈ A) X ∧ S ⊆ X ∧ S.card=forcing A ∧
      (∀ Y, Maximum (· ∈ A) Y → S ⊆ Y → Y=X) ∧
      ∀ Y T, Maximum (· ∈ A) Y → T ⊆ Y →
        (∀ Z, Maximum (· ∈ A) Z → T ⊆ Z → Z=Y) → S.card ≤ T.card := by
  obtain ⟨X,S,m,t,c,u⟩ := (witness_iff A _).mpr (le_refl _)
  have le := (witness_iff A S.card).mp ⟨X,S,m,t,le_refl _,u⟩
  exact ⟨X,S,m,t,le_antisymm c le,u,fun Y T h g uniq =>
    c.trans ((witness_iff A _).mp ⟨Y,T,h,g,le_refl _,uniq⟩)⟩

def Hexagonal (A : Finset Pt) := A.Nonempty ∧ Meets A ∧ HoleFree A
def HasPerfect (A : Finset Pt) := ∃ M : Pt → Pt → Prop, Perfect ⟨(· ∈ A),M⟩

theorem realizes_iff (k h : ℕ) :
    Realizes k h ↔ ∃ A : Finset Pt, A.card=h ∧ Hexagonal A ∧ HasPerfect A ∧ forcing A=k := by
  constructor
  · rintro ⟨A,m,f,g,b⟩
    exact ⟨A,m,flat_iff_holeFree.mp f,g,le_antisymm
      ((witness_iff A _).mp ((b _).mpr (le_refl _)))
      ((b _).mp ((witness_iff A _).mpr (le_refl _)))⟩
  · rintro ⟨A,m,f,g,rfl⟩
    exact ⟨A,m,flat_iff_holeFree.mpr f,g,witness_iff A⟩

/-- A statement directly in the language of finite cell sets.
The inequalities characterize the ceiling without natural subtraction. -/
theorem answer (k h : ℕ) :
    (∃ A : Finset Pt, A.card=h ∧ Hexagonal A ∧ HasPerfect A ∧ forcing A=k) ↔
    (k=1 ∧ 1 ≤ h) ∨ (k=2 ∧ 13 ≤ h) ∨ (3 ≤ k ∧ 35*k ≤ 4*h+17) := by
  rw [← realizes_iff, exact_sizes]
  by_cases p : 3 ≤ k
  · have := ceil_formula p
    omega
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;>
    simp [sizeFormula]

theorem graph_minimum {k : ℕ} (hk : 1 ≤ k) :
    (∃ A : Finset Pt, A.card=H k ∧ Hexagonal A ∧ HasPerfect A ∧ forcing A=k) ∧
    ∀ A, Hexagonal A → HasPerfect A → forcing A=k → H k ≤ A.card := by
  obtain ⟨a,b⟩ := is_minimum hk
  exact ⟨(realizes_iff ..).mp a,fun A f m g =>
    b _ ((realizes_iff ..).mpr ⟨A,rfl,f,m,g⟩)⟩

theorem boundary_answer (k h : ℕ) :
    (∃ A : Finset Pt, A.card=h ∧ SimpleBoundary A ∧ HasPerfect A ∧ forcing A=k) ↔
    (k=1 ∧ 1 ≤ h) ∨ (k=2 ∧ 13 ≤ h) ∨ (3 ≤ k ∧ 35*k ≤ 4*h+17) := by
  simp only [← answer k h, Hexagonal, ← flat_iff_holeFree, ← flat_iff_simple]

theorem World.actual_lower (D : World) :
    1 ≤ forcing D.A ∧ H (forcing D.A) ≤ D.A.card := by
  rw [formula]
  exact D.lower (witness_iff D.A)

theorem World.actual_tight (D : World) (hk : 3 ≤ forcing D.A) (eq : D.A.card=H (forcing D.A)) :
    (D.starts true).card=forcing D.A ∧ (D.starts false).card=forcing D.A ∧
    ∀ t : D.Gate, (D.room t.val).card=D.numContact t + D.numRegion t :=
  D.tight hk (D.firm (witness_iff D.A)) (eq.trans (formula _))

theorem World.actual_stability (D : World) (h : 3 ≤ forcing D.A) :
    2*forcing D.A ≤ Fintype.card D.Gate ∧
    70*forcing D.A + 31*(Fintype.card D.Gate-2*forcing D.A) +
      8*(∑ t : D.Gate, ((D.room t.val).card - (D.numContact t + D.numRegion t))) ≤
    8*D.A.card+34 :=
  D.stability h (D.firm (witness_iff D.A))
end Hex.Honey
