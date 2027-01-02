import TideSummary
import CrestCount

/-! All profiles modulo the four-order period. Each of the fifteen entries occurs for every block starting at order fifteen. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores.Grading
open Grow.Rooms World
variable {D E : World} {r d l v j n b : ℕ}
set_option maxHeartbeats 1900000
abbrev Mode := ℕ × ℕ × ℕ × ℕ

def modes : List Mode :=
  [(0,0,0,0),
   (1,0,0,0),
   (2,0,0,0),
   (2,1,0,0),
   (2,1,0,1),
   (2,2,0,0),
   (2,2,0,1),
   (3,0,0,0),
   (3,1,0,0),
   (3,1,0,1),
   (3,1,1,1),
   (3,2,0,0),
   (3,2,0,1),
   (3,2,1,1),
   (3,2,0,2)]

noncomputable def tag (D : World) (k : ℕ) : Mode :=
  ((k-3)%4,∑ i, (D.figures i).D,D.losses.card,(D.forks 3).card)

theorem listed_rule (hk : 3≤k) {q : ℕ} (e : CensusRule k v l q) :
    ((k-3)%4,debt q,l,v) ∈ modes := by
  have z := forget_valency e
  have w : l=0 ∨ (l=1 ∧ v=1 ∧ k%4=2) := by
    unfold CensusRule JunctionRule at e
    split at e <;> omega
  have finite : ∀ x ∈ List.range 4, ∀ d ∈ List.range 3, ∀ l ∈ List.range 2,
      ∀ v ∈ List.range 3, (x≤1 → d=0) → v≤d → (v=2 → x=3) →
      (l=1 → x=3 ∧ v=1) → (x,d,l,v) ∈ modes := by decide +kernel
  obtain ⟨b₁,b₂,b₃,_,b₄⟩ := restrict_residues z
  apply finite
  all_goals (try simp only [List.mem_range])
  all_goals omega

theorem listed (hk : 3≤k) (a : Optimal D.A k) : tag D k ∈ modes := by
  obtain ⟨q,p⟩ := crest_exists D
  have y : Census D (D.forks 3).card D.losses.card q := ⟨rfl,rfl,p⟩
  rw [tag,(crest_bounds hk a p).2]
  exact listed_rule hk (census_must hk ⟨D,a,y⟩)

theorem step_small {m : Mode} (h : m ∈ modes) : m.1≤3 :=
  (show ∀ x ∈ modes, x.1≤3 from by decide) m h

def order (n : ℕ) (m : Mode) := 4*n+3+m.1

theorem floor_step (hk : 3≤k) (D : World) :
    order ((k-3)/4) (tag D k)=k := by
  simp only [order,tag]
  omega

def choice (d : ℕ) := if d=0 then 0 else if d=1 then 5 else 2

theorem seed_mode {r d l v : ℕ} (h : (r,d,l,v) ∈ modes) :
    CensusRule (15+r) v l (choice d) ∧ debt (choice d)=d := by
  simp only [modes,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z <;>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := z <;>
    simp only [CensusRule,RootChoice,JunctionRule,choice,debt] <;> decide

theorem tower {m : Mode} (h : m ∈ modes) (u : 3≤n) :
    ∃ D : World, Optimal D.A (order n m) ∧ tag D (order n m)=m := by
  obtain ⟨r,d,l,v⟩ := m
  have f := step_small h
  change r≤3 at f
  obtain ⟨o,z⟩ := seed_mode h
  have w : CensusRule (4*n+3+r) v l (choice d) := by
    unfold CensusRule RootChoice JunctionRule at o ⊢
    split_ifs at * <;> omega
  obtain ⟨D,a,b⟩ := (census_exact (by omega : 3≤4*n+3+r)).mpr w
  refine ⟨D,a,?_⟩
  change tag D (4*n+3+r)=(r,d,l,v)
  rw [tag,(crest_bounds (by omega) a b.2.2).2,z,b.2.1,b.1]
  exact congrArg (fun x => (x,d,l,v)) (by omega)

end Shores.Grading

end Hex.Honey
