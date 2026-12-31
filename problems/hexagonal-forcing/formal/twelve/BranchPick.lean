import BranchShift

/-! Two direct branches give six rooted forms, and an eight-port root gives four. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {D : World} {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}
variable {a b x y z p q : D.Area}
theorem FrameSix.from_first (m : FrameSix r a b h x i y a q) :
    ∃ t, Formation16 r t := by
  have w := m.two.base
  simp only [mem_insert,mem_singleton] at w
  rcases w with w|w|w|w <;> subst q
  · exact ⟨.directSix,a,b,h,x,i,y,m⟩
  · exact ⟨.chainSix,a,b,h,x,i,y,m⟩
  · exact ⟨.forkSix,a,b,h,x,i,y,m⟩
  · exact ⟨.evenSix,a,b,h,x,i,y,m⟩

theorem FrameSix.pick (m : FrameSix r a b h x i y p q) :
    ∃ t, Formation16 r t := by
  have w := m.one.base
  simp only [mem_insert,mem_singleton] at w
  rcases w with w|w|w
  · subst p
    have t := m.two.base
    simp only [mem_insert,mem_singleton] at t
    rcases t with t|t|t|t <;> subst q
    · exact ⟨.starSix,a,b,h,x,i,y,m⟩
    · exact ⟨.indirectSix,a,b,h,x,i,y,m⟩
    · exact (m.late (fun e => m.one.fresh (mem_insert.mpr (.inl e.symm)))).from_first
    · exact (m.late (fun e => m.one.fresh (by rw [e];simp))).turn.from_first
  · subst p
    exact m.from_first
  subst p
  exact m.turn.from_first

theorem FrameEight.pick (m : FrameEight r h x i y j z p q) :
    ∃ t, Formation16 r t := by
  have a := m.two.base
  have b := m.three.base
  have n : x≠y := fun v => m.two.fresh (mem_singleton.mpr v.symm)
  simp only [mem_insert,mem_singleton] at a b
  rcases a with a|a <;> subst p <;> rcases b with b|b|b <;> subst q
  · exact ⟨.starEight,h,x,i,y,j,z,m⟩
  · exact ⟨.pairEight,i,y,j,z,h,x,m.begin.late n.symm⟩
  · exact ⟨.pairEight,h,x,j,z,i,y,m.late n⟩
  · exact ⟨.pairEight,h,x,i,y,j,z,m⟩
  · exact ⟨.chainEight,h,x,i,y,j,z,m⟩
  · exact ⟨.forkEight,h,x,i,y,j,z,m⟩

end Hex.Honey.World
