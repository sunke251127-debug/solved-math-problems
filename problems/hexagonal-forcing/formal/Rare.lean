import NoTriangle
import SingleArea

/-! Structure of all optima. There are at most three regions outside
the four- and six-terminal zero-defect types, for arbitrary k. -/
namespace Hex
def Region.basic (r : Region) := r.D=0 ∧ (r.q=4 ∨ r.q=6)
def Region.listed (r : Region) : Prop :=
  (r.q=2 ∧ r.D=2 ∧ r.x=0 ∧ r.y=1 ∧ r.z=0) ∨
  (r.y=0 ∧ r.x=r.q ∧ (
    (r.q=4 ∧ r.D=0 ∧ r.z=1) ∨
    (r.q=4 ∧ r.D=2 ∧ r.z=2) ∨
    (r.q=5 ∧ r.D=1 ∧ r.z=3) ∨
    (r.q=6 ∧ r.D=0 ∧ r.z=4) ∨
    (r.q=7 ∧ r.D=1 ∧ r.z=6) ∨
    (r.q=8 ∧ r.D=0 ∧ r.z=7) ∨
    (r.q=10 ∧ r.D=0 ∧ r.z=10) ∨
    (r.q=12 ∧ r.D=0 ∧ r.z=13)))

theorem Region.classify (r : Region) (t : r.x+2*r.y=r.q)
    (g : r.q+4*r.D ≤ 12) (h : r.q ≠ 3) : r.listed := by
  have := r.budget_eq
  by_cases y : r.y=0
  · have x : r.x=r.q := by omega
    have d : r.D=0 ∨ r.D=1 ∨ r.D=2 := by omega
    refine .inr ⟨y,x,?_⟩
    rcases d with d|d|d
    · have e : r.q=4 ∨ r.q=6 ∨ r.q=8 ∨ r.q=10 ∨ r.q=12 := by omega
      rcases e with e|e|e|e|e <;> simp [e,d] <;> omega
    · have e : r.q=5 ∨ r.q=7 := by omega
      rcases e with e|e <;> simp [e,d] <;> omega
    · exact .inr (.inl (by omega))
  · left
    cases r.shape with
    | double _ _ _ _ => omega
    | clique _ _ _ _ => omega
    | expanded _ _ => omega

theorem Region.high (r : Region) (l : r.listed) (h : ¬r.basic) : 8 ≤ r.q+4*r.D := by
  unfold listed at l
  unfold basic at h
  omega

namespace Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ}

theorem contact_one (hk : 3 ≤ k) (eq : forcing D.A=k) (z : D.A.card=H k)
    (i : D.Area) (t : D.Gate) :
    lengthT i.val (D.room t.val) = if 0 < segs i.val (D.room t.val) then 1 else 0 := by
  have l := (D.area_limit hk eq z i).1
  have m : lengthT i.val (D.room t.val) ≤ 1 :=
    (D.sector i).all_short (by change (D.figures i).q+4*(D.figures i).D ≤ 12;omega) t
  have := contact_pos (D.diff i t)
  split <;> omega

theorem gate_size (hk : 3 ≤ k) (eq : forcing D.A=k) (z : D.A.card=H k)
    (t : D.Gate) : (D.room t.val).card=2*D.numRegion t := by
  subst k
  have e : D.numContact t=D.numRegion t :=
    sum_congr rfl (fun i _ => D.contact_one hk rfl z i t)
  rw [(D.actual_tight hk z).2.2 t,e,two_mul]

theorem region_list (hk : 3 ≤ k) (eq : forcing D.A=k) (z : D.A.card=H k)
    (i : D.Area) : (D.figures i).listed := by
  subst k
  have n : 2 ≤ forcing D.A := by omega
  have s := D.separated n (D.firm (witness_iff D.A))
  have l := (D.area_limit hk rfl z i).1
  have m : (D.figures i).q+4*(D.figures i).D ≤ 12 := by omega
  exact (D.figures i).classify ((D.sector i).contact_total m) m (D.no_triangle s i m)

noncomputable def exceptions :=
  (univ : Finset D.Area).filter (fun i => ¬(D.figures i).basic)

theorem rare (hk : 3 ≤ k) (eq : forcing D.A=k) (z : D.A.card=H k) :
    D.exceptions.card ≤ (k-3)%4 ∧ D.exceptions.card ≤ 3 := by
  subst k
  have lo := D.firm (witness_iff D.A)
  have n : 2 ≤ forcing D.A := by omega
  letI := D.area_non n lo
  have s := D.separated n lo
  have b : 4 < Fintype.card D.Gate := by have := D.gates_lower n lo;omega
  let P := D.certificate s b
  have count := (P.optimum_slack hk lo ((D.explicit_area s b).trans (z.trans (formula _)))).1
  have t (i : D.Area) :
      (if i ∈ D.exceptions then 2 else 0) ≤ P.slack i := by
    split
    next m =>
      have h := (D.figures i).high (D.region_list hk rfl z i) (mem_filter.mp m).2
      have u : 8 ≤ (P.cells i).q+4*(P.cells i).D := h
      have := P.slack_exact i
      omega
    next => exact Nat.zero_le _
  have y := sum_le_sum (s:=univ) (fun i _ => t i)
  have e : (∑ i, if i ∈ D.exceptions then 2 else 0)=D.exceptions.card*2 := by
    have u : univ.filter (fun i => i ∈ D.exceptions) = D.exceptions := by
      ext i;rw [mem_filter,and_iff_right (mem_univ _)]
    rw [← sum_filter,u,sum_const,nsmul_eq_mul,Nat.cast_id]
  rw [e] at y
  omega
end Honey.World
end Hex
