import TideStart

/-! An executable inverse at the least positive increment, including rejection when no diagram realizes the given score. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores.Grading
open Grow.Rooms World
variable {D E : World} {r d l v j n b : ℕ}
set_option maxHeartbeats 4400000
variable {m : Mode} {z : ℤ} {x y : Parameters}

def profile (n : ℕ) (m : Mode) : Parameters :=
  let k := order n m
  let (_,d,l,v) := m
  let f := 2*n+d
  (k,d,l,2*k+v-f,f-2*v,v)

def blockAt (z : ℤ) (m : Mode) := ((z-origin (1,1,6) m)/20).toNat

def candidates (z : ℤ) := modes.filter fun m =>
    decide (cutoff m≤blockAt z m ∧ line (1,1,6) (blockAt z m) m=z)

def answers (z : ℤ) := (candidates z).map fun m => profile (blockAt z m) m

theorem block_at_line (m : Mode) (n : ℕ) :
    blockAt (line (1,1,6) n m) m=n := by
  rw [blockAt,line,show pitch (1,1,6)=20 by decide]
  omega

theorem answers_iff :
    x ∈ answers z ↔ ∃ m ∈ modes, ∃ n : ℕ,
      cutoff m≤n ∧ line (1,1,6) n m=z ∧ profile n m=x := by
  constructor
  · intro g
    obtain ⟨m,a,e⟩ := List.mem_map.mp g
    obtain ⟨h,w⟩ := List.mem_filter.mp a
    obtain ⟨u,v⟩ := of_decide_eq_true w
    exact ⟨m,h,_,u,v,e⟩
  rintro ⟨m,h,n,u,rfl,rfl⟩
  apply List.mem_map.mpr
  refine ⟨m,List.mem_filter.mpr ⟨h,?_⟩,?_⟩
  · rw [block_at_line]
    exact decide_eq_true (And.intro u rfl)
  rw [block_at_line]

theorem profile_eq (hk : 3≤k) (a : Optimal D.A k) :
    profile ((k-3)/4) (tag D k)=decode (totals D.A) := by
  obtain ⟨u,v,_⟩ := D.end_tally hk a
  rw [recover_parameters hk a]
  have g := floor_step hk D
  unfold profile
  simp only [tag] at g ⊢
  rw [g]
  simp only [Prod.mk.injEq]
  exact ⟨trivial,trivial,trivial,by omega,by omega,trivial⟩

theorem score_inverse :
    x ∈ answers z ↔ ∃ (D : World) (k : ℕ), 3≤k ∧ Optimal D.A k ∧
      points (1,1,6) D.A=z ∧ decode (totals D.A)=x := by
  rw [answers_iff]
  constructor
  · rintro ⟨m,h,n,u,rfl,rfl⟩
    obtain ⟨D,a,f⟩ := attain_line h u
    have w : 3≤order n m := by unfold order; omega
    refine ⟨D,_,w,a,?_,?_⟩
    · rw [affine w a,f,order_div h]
    rw [← profile_eq w a,f,order_div h]
  rintro ⟨D,k,hk,a,rfl,rfl⟩
  exact ⟨_,listed hk a,_,cutoff_must hk a,(affine hk a _).symm,profile_eq hk a⟩

theorem score_unique (h : x ∈ answers z) (q : y ∈ answers z) : x=y := by
  obtain ⟨D,k,hk,a,rfl,rfl⟩ := score_inverse.mp h
  obtain ⟨E,j,hj,b,e,rfl⟩ := score_inverse.mp q
  obtain ⟨rfl,f⟩ := fast hk a hj b e.symm
  rw [← profile_eq hk a,← profile_eq hj b,f]

theorem score_impossible :
    answers z=[] ↔ ¬∃ (D : World) (k : ℕ), 3≤k ∧ Optimal D.A k ∧ points (1,1,6) D.A=z := by
  constructor
  · rintro a ⟨D,k,hk,p,e⟩
    have f := score_inverse.mpr (show ∃ (B : World) (j : ℕ), 3≤j ∧ Optimal B.A j ∧
      points (1,1,6) B.A=z ∧ decode (totals B.A)=decode (totals D.A) from ⟨D,k,hk,p,e,rfl⟩)
    rw [a] at f
    exact List.not_mem_nil f
  intro u
  by_contra h
  obtain ⟨x,p⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨D,k,hk,a,e,_⟩ := score_inverse.mp p
  exact u ⟨D,k,hk,a,e⟩

end Shores.Grading

end Hex.Honey
