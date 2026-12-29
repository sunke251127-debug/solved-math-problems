import TriplePairStop
import TrineRays
import SignedTypes
import TrivialType

/-! A ternary terminal limits the whole lattice stabilizer to at most two elements. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

theorem shape_triple (m : ShowsMode A v n q) (x : 0<v) : HasTriple A := by
  obtain ⟨D,rfl,h⟩ := m
  exact ⟨D,rfl,card_pos.mp (by rw [h.1];exact x)⟩

theorem lower (hk : 1≤k) (a : Optimal A k) (t : HasTriple A) : 9≤k := by
  obtain ⟨D,rfl,b⟩ := t
  have r : 3≤k := by
    by_contra! u
    rw [(D.low_forks a hk (by omega)).1] at b
    exact not_nonempty_empty b
  exact (D.fork_min r a b).1

theorem cannot_pair (hk : 1≤k) (a : Optimal A k) (t : HasTriple A) :
    ¬TwoAxes A := by
  have g := lower hk a t
  obtain ⟨D,rfl,b⟩ := t
  intro m
  obtain ⟨p⟩ := PairAxes.of_axes (D:=D) m
  exact nonempty_iff_ne_empty.mp b (p.no_forks (by omega) a)

theorem trine_half (hk : 1≤k) (a : Optimal A k) (t : HasTriple A)
    (h : Twofold A) : OnlyHalf A :=
  ⟨h,fun v => cannot_pair hk a t ⟨h,v⟩⟩

theorem trine_single (hk : 1≤k) (a : Optimal A k) (t : HasTriple A)
    (h : AxisSign s A) : SingleAxis s A :=
  ⟨⟨fun v => cannot_pair hk a t ⟨v,h.mirror⟩,
      fun u => threefold_no_triples (by have := lower hk a t;omega) a u t⟩,h⟩

theorem three_groups (hk : 1≤k) (a : Optimal A k) (t : HasTriple A) :
    Asymmetric A ∨ OnlyHalf A ∨ ∃ b, SingleAxis b A := by
  have u := lower hk a t
  by_cases g : Twofold A
  · exact .inr (.inl (trine_half hk a t g))
  by_cases m : ParityMotion true A A
  · obtain ⟨f,b,v⟩ := m
    exact .inr (.inr ⟨_,trine_single hk a t ⟨f,b,rfl,v⟩⟩)
  exact .inl ((asymmetric_iff (card_pos.mpr a.1.1)).mp
    (bare_iff.mpr ⟨⟨g,fun r => threefold_no_triples (by omega) a r t⟩,m⟩))

end Ternary

end Hex.Honey
