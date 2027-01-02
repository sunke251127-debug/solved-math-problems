import TideSpectrum

/-! Locate the first occurrence of each of the fifteen progressions. At order ten the defect-one, lossless ternary profile needs a seven-contact region. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores.Grading
open Grow.Rooms World
variable {D E : World} {r d l v j n b : ℕ}
set_option maxHeartbeats 4000000
variable {m : Mode}

def cutoff (m : Mode) : ℕ :=
  let (r,d,l,v) := m
  if v=0 then 0 else if v=2 ∨ (d=1 ∧ (r=2 ∨ l=1)) then 2 else 1

def witnessQ (m : Mode) : ℕ :=
  let (r,d,l,v) := m
  if d=1 ∧ r=3 ∧ v=1 ∧ l=0 then 7 else choice d

theorem cutoff_of_rule {q : ℕ} (h : CensusRule k v l q) :
    cutoff ((k-3)%4,debt q,l,v)≤(k-3)/4 := by
  simp only [cutoff,debt]
  unfold CensusRule JunctionRule at h
  split_ifs at * <;> omega

theorem cutoff_must (hk : 3≤k) (a : Optimal D.A k) :
    cutoff (tag D k)≤(k-3)/4 := by
  obtain ⟨q,p⟩ := crest_exists D
  have y : Census D (D.forks 3).card D.losses.card q := ⟨rfl,rfl,p⟩
  rw [tag,(crest_bounds hk a p).2]
  exact cutoff_of_rule (census_must hk ⟨D,a,y⟩)

theorem cutoff_rule (h : (r,d,l,v) ∈ modes) (u : cutoff (r,d,l,v)≤n) :
    CensusRule (4*n+3+r) v l (witnessQ (r,d,l,v)) ∧ debt (witnessQ (r,d,l,v))=d := by
  simp only [modes,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z <;>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := z <;>
    norm_num [cutoff,witnessQ,choice,CensusRule,RootChoice,JunctionRule,debt] at u ⊢ <;> omega

theorem attain_line (h : m ∈ modes) (u : cutoff m≤n) :
    ∃ D : World, Optimal D.A (order n m) ∧ tag D (order n m)=m := by
  obtain ⟨r,d,l,v⟩ := m
  have f := step_small h
  change r≤3 at f
  obtain ⟨w,z⟩ := cutoff_rule h u
  obtain ⟨D,a,b⟩ := (census_exact (by omega : 3≤4*n+3+r)).mpr w
  refine ⟨D,a,?_⟩
  change tag D (4*n+3+r)=(r,d,l,v)
  rw [tag,(crest_bounds (by omega) a b.2.2).2,z,b.2.1,b.1]
  exact congrArg (fun x => (x,d,l,v)) (by omega)

theorem image_exact (s : Scale) (z : ℤ) :
    (∃ (D : World) (k : ℕ), 3≤k ∧ Optimal D.A k ∧ points s D.A=z) ↔
    ∃ m ∈ modes, ∃ n : ℕ, cutoff m≤n ∧ line s n m=z := by
  constructor
  · rintro ⟨D,k,hk,a,rfl⟩
    exact ⟨_,listed hk a,_,cutoff_must hk a,(affine hk a s).symm⟩
  rintro ⟨m,h,n,u,rfl⟩
  obtain ⟨D,a,y⟩ := attain_line h u
  have g : 3≤order n m := by unfold order; omega
  exact ⟨D,_,g,a,by rw [affine g a,order_div h,y]⟩

end Shores.Grading

end Hex.Honey
