import DeepCells

/-! The slack in the terminal bound pays for all enclosed cells in that
terminal, even if the terminal is shared and its interfaces are long. -/
namespace Hex.Honey
open Finset
open scoped Classical
namespace World
variable (D : World)

theorem terminal_extra (t : D.Gate) :
    D.numContact t + D.numRegion t + (Honey.enclosed D.A (D.room t.val)).card ≤
      (D.room t.val).card := by
  let A := D.room t.val
  let c := D.hue t.val
  have d : Disjoint A D.rest := D.room_sep.symm.mono_left (D.terminals.suball t)
  have g : Guard A D.rest c := D.guarded (D.gate t) D.rest_sub d
  have e : Guard A (D.A \ A) c := D.guarded (D.gate t) sdiff_subset
    (disjoint_left.mpr (fun _ m l => (mem_sdiff.mp l).2 m))
  have b : Balanced A := D.end_balanced (D.gate t)
  have f : Flat A := D.end_flat (D.gate t)
  have each (p) (m : p ∈ A) :
      (2+(corners p ∩ colour (buried A) (!c)).card)+(if Wrapped D.A p then 1 else 0) ≤
        degreeA A p + (corners p ∩ missed A D.rest c).card := by
    split
    next w =>
      have u (i : I) (v : freeAt (ringBits A p) i=true) : tint i=c := by
        have z : p+dir i ∉ A := by
          intro n
          have r := (true_bits ..).mpr n
          simp [freeAt,r] at v
        exact e (corner p i) ((apex_at m i).mpr v) ((corner_verts ..).mpr
          (.inr (.inl (mem_sdiff.mpr ⟨w i,z⟩))))
      rw [degree_six,visits_six,crosses m]
      have := opposite_capacity _ _ u
      omega
    next => exact g.each d m
  have a := sum_le_sum each
  have l : (∑ v ∈ colour (buried A) (!c), starV A v)=3*deep A (!c) := by
    rw [sum_congr rfl (g:=fun _ => 3)
      (by intro v m;exact in_buried.mp (in_colour.mp m).1),sum_const,nsmul_eq_mul,Nat.cast_id,
      mul_comm]
    rfl
  have r : (∑ v ∈ missed A D.rest c, starV A v)=(missed A D.rest c).card := by
    rw [sum_congr rfl (g:=fun _ => 1)
      (by intro v m;exact in_apex.mp (in_colour.mp (mem_sdiff.mp m).1).1),
      sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,
    ← enclosed_sum,degree_internal,← star_sum,← star_sum,l,r,b.opposite f] at a
  have g1 := g.split
  have g2 := b.span f c
  have g3 := (b.counts f c).2.2.2.2
  rw [← D.uses]
  change along A D.rest + (Honey.enclosed D.A A).card ≤ A.card
  omega

end World
end Hex.Honey
