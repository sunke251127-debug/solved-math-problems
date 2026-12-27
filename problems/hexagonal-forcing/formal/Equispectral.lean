import FamilyCount
import Bank4T
import Bank5T
import Bank6T
import CountSpectra

/-! An explicit subfamily with a complete congruence classification,
and an exponential lower bound for a single spectrum on actual optima. -/
namespace Hex.Honey.Charge
open Finset Series Signal Grow
open scoped Classical

def library : (r : ℕ) → r < 4 → Atlas r
  | 0,_ => basic
  | 1,_ => ⟨heads1,inserts⟩
  | 2,_ => ⟨heads2,inserts⟩
  | 3,_ => ⟨heads3,inserts⟩
  | _+4,h => False.elim (by omega)

variable {r n : ℕ}

theorem count_all (a : r<4) (h : 0<n) :
    ((library r a).classes n).card=familyCount r n := by
  by_cases p : r=0
  · subst r
    exact zero_count h
  exact extra_count _ (by omega) h

theorem Atlas.representatives (D : Atlas r) (a : r<4) (n : ℕ) :
    ∃ f : Fin (D.classes n).card → Finset Pt,
      (∀ i, Optimal (f i) (3+r+4*n) ∧ ClosedLaw (f i) r n) ∧
      (∀ i j, Congruent (f i) (f j) → i=j) ∧
      ∀ W : Signal r, W.len=n → ∃! i, Congruent (D.draw W) (f i) := by
  let T := D.classes n
  have o : ∀ u : T, ∃ W ∈ pool r n, D.fiber n W=u.val := fun u => mem_image.mp u.property
  choose w m e using o
  let c := T.equivFin.symm
  let f := fun i => D.draw (w (c i))
  have z : ∀ i j, Congruent (f i) (f j) → i=j := by
    intro i j h
    apply c.injective
    apply Subtype.ext
    rw [← e,← e]
    exact D.common h
  refine ⟨f,?_,z,?_⟩
  · intro i
    have u := (D.built (w (c i))).best a
    rw [in_pool.mp (m _)] at u
    exact u
  intro W l
  let t : T := ⟨D.fiber n W,mem_image_of_mem _ (in_pool.mpr l)⟩
  obtain ⟨j,b⟩ := c.surjective t
  have h : D.fiber n (w (c j))=D.fiber n W := (e _).trans (congrArg Subtype.val b)
  have y : Congruent (D.draw W) (f j) :=
    (D.in_fiber.mp (h ▸ D.own (in_pool.mp (m (c j))) : w (c j) ∈ D.fiber n W)).2
  exact ⟨j,y,fun i g => z _ _ (g.symm.trans y)⟩

theorem census (a : r<4) (h : 0<n) :
    ∃ f : Fin (familyCount r n) → Finset Pt,
      (∀ i, Optimal (f i) (3+r+4*n) ∧ ClosedLaw (f i) r n) ∧
      (∀ i j, Congruent (f i) (f j) → i=j) ∧
      ∀ W : Signal r, W.len=n → ∃! i, Congruent ((library r a).draw W) (f i) := by
  rw [← count_all a h]
  exact (library r a).representatives a n

theorem same_spectrum (a : r<4) (h : 0<n) :
    SameClass (3+r+4*n) (familyCount r n) (2^r*total n) := by
  obtain ⟨f,g,d,_⟩ := census a h
  exact ⟨f,fun i => ⟨(g i).1,(g i).2.counts.1⟩,d,fun i j k =>
    ((g i).2.bins k).trans ((g j).2.bins k).symm⟩

theorem family_lower (r : ℕ) (h : 0<n) : 6^n ≤ familyCount r n := by
  rw [familyCount]
  split
  · have y : 2^(n+1) ≤ (6:ℕ)^n := by
      calc
        _ ≤ 2^(2*n) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ _ := by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
    exact Nat.le_sub_of_add_le (calc
      _ ≤ (6:ℕ)^n+6^n := Nat.add_le_add_left y _
      _ ≤ _ := by rw [← two_mul];exact Nat.le_add_right _ _)
  exact Nat.le_mul_of_pos_left _ (by unfold seeds;split_ifs <;> decide)

theorem exponential (k : ℕ) (h : 7≤k) :
    ∃ m, SameClass k (6^((k-3)/4)) m := by
  let r := (k-3)%4
  let n := (k-3)/4
  have a : r<4 := Nat.mod_lt _ (by decide)
  have b : 0<n := by unfold n;omega
  have t := same_spectrum a b
  rw [show 3+r+4*n=k by unfold r n;omega] at t
  obtain ⟨f,g,d,p⟩ := t
  let u : Fin (6^n) → Fin (familyCount r n) := Fin.castLE (family_lower r b)
  exact ⟨_,f ∘ u,fun i => g _,fun _ _ z => Fin.ext
    (congrArg (@Fin.val (familyCount r n)) (d _ _ z)),fun _ _ => p _ _⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem billion_twins :
    H 46=399 ∧ SameClass 46 1693052928 79171964325676168091805941760 := by
  have a := same_spectrum (r:=3) (n:=10) (by decide) (by decide)
  rw [show familyCount 3 10=1693052928 by decide,
      show 2^3*total 10=79171964325676168091805941760 by decide +kernel] at a
  exact ⟨(main_result.2.2 46 (by decide)).1,a⟩

end Hex.Honey.Charge
