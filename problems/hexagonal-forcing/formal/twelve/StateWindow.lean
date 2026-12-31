import DuoSignal

/-! Restriction onto the original legal states preserves the whole order on its vertices, including strict comparisons. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

variable {P Q R : Patch} {U : Finset V}

structure StateWindow (P Q : Patch) : Prop where
  sub : ∀ x, P.C x → Q.C x
  read : ∀ f, Legal Q f → Legal P f
  lift : ∀ f, Legal P f → ∃ g, Legal Q g ∧ ∀ v, Live P.C v → g v=f v

theorem StateWindow.trans (x : StateWindow P Q) (y : StateWindow Q R) : StateWindow P R := by
  refine ⟨fun _ i => y.sub _ (x.sub _ i),fun _ m => x.read _ (y.read _ m),?_⟩
  intro f m
  obtain ⟨h,w,b⟩ := x.lift f m
  obtain ⟨g,u,e⟩ := y.lift h w
  refine ⟨_,u,fun v p => (e v ?_).trans (b v p)⟩
  obtain ⟨s,t,⟨r,i,j⟩,v⟩ := p
  exact ⟨s,t,⟨r,x.sub r i,j⟩,v⟩

theorem OverlapAt.window (a : OverlapAt P Q U) (u : UniformOn P U) :
    StateWindow P (overlay P Q U) :=
  ⟨fun _ h => .inl h,fun _ h => (a.legal.mp h).1,a.extend_state u⟩

namespace World
variable {D E : World} {v w : V}

theorem edge_of_states (m : v ∈ D.U) (n : w ∈ D.U) :
    D.le (D.lab v) (D.lab w) ↔ ∀ f, Legal D.patch f → f v=true → f w=true := by
  constructor
  · intro h f a i
    obtain ⟨u,r⟩ := D.read a
    rw [← r _ n]
    exact u _ _ h ((r _ m).trans i)
  intro h
  exact state_detect D.law fun f a => h _ (D.write a)

theorem window_sub (x : StateWindow D.patch E.patch) : D.A ⊆ E.A :=
  fun _ i => x.sub _ i

theorem window_live (x : StateWindow D.patch E.patch) : D.U ⊆ E.U :=
  verts_mono (window_sub x)

theorem window_order (x : StateWindow D.patch E.patch) (m : v ∈ D.U) (n : w ∈ D.U) :
    D.le (D.lab v) (D.lab w) ↔ E.le (E.lab v) (E.lab w) := by
  rw [edge_of_states m n,edge_of_states (window_live x m) (window_live x n)]
  constructor
  · exact fun h f a => h f (x.read f a)
  intro h f a i
  obtain ⟨g,u,e⟩ := x.lift f a
  rw [← e _ (D.live_iff.mpr n)]
  exact h g u ((e _ (D.live_iff.mpr m)).trans i)

theorem window_block (x : StateWindow D.patch E.patch) (m : v ∈ D.U) (n : w ∈ D.U)
    (e : E.lab v=E.lab w) : D.lab v=D.lab w :=
  D.anti ((window_order x m n).mpr (by rw [e];exact E.refl _))
    ((window_order x n m).mpr (by rw [e];exact E.refl _))

end World

end Hex.Honey
