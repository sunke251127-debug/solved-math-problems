import TwigMenu

/-! Two to four root sizes. The entries of a nonroot histogram need not appear in the same order as the geometric ports. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {M N W : Loads}
variable {r u : Pose} {l : ℕ} {e f : Limb} {L : List Limb}
variable {R S T : Multiset ℕ} {G : List Pose} {V : List ℕ}

theorem serves2 {b0 : Bay} (s0 : Offers b0 1) :
    Serves [b0] 2 := by
  apply (serves_one _).next
  intro L h
  simp only [menu,List.mem_cons,List.not_mem_nil,or_false] at h
  subst L
  exact (Request.cons (s0.hit 1 [] (by decide) (by decide))
        Request.nil).trim rfl (by decide +kernel)

theorem serves3 {b0 b1 : Bay} (s0 : Offers b0 2) (s1 : Offers b1 1) :
    Serves [b0,b1] 3 := by
  have p := serves2 (s0.down (show 1≤2 by decide))
  apply (p.extend b1).next
  intro L h
  simp only [menu,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact (Request.cons (s0.hit 1 [] (by decide) (by decide))
        (Request.cons (s1.hit 1 [] (by decide) (by decide))
        Request.nil)).trim rfl (by decide +kernel)
  · exact (Request.cons (s0.hit 2 [1] (by decide) (by decide))
        (Request.push b1 Request.nil)).trim rfl (by decide +kernel)

theorem serves4 {b0 b1 b2 : Bay} (s0 : Offers b0 3) (s1 : Offers b1 1) (s2 : Offers b2 1) :
    Serves [b0,b1,b2] 4 := by
  have p := serves3 (s0.down (show 2≤3 by decide)) s1
  apply (p.extend b2).next
  intro L h
  simp only [menu,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact (Request.cons (s0.hit 1 [] (by decide) (by decide))
        (Request.cons (s1.hit 1 [] (by decide) (by decide))
        (Request.cons (s2.hit 1 [] (by decide) (by decide))
        Request.nil))).trim rfl (by decide +kernel)
  · exact (Request.cons (s0.hit 2 [1] (by decide) (by decide))
        (Request.cons (s1.hit 1 [] (by decide) (by decide))
        (Request.push b2 Request.nil))).trim rfl (by decide +kernel)
  · exact (Request.cons (s0.hit 3 [1,1] (by decide) (by decide))
        (Request.push b1 (Request.push b2 Request.nil))).trim rfl (by decide +kernel)
  · exact (Request.cons (s0.hit 3 [1,2] (by decide) (by decide))
        (Request.push b1 (Request.push b2 Request.nil))).trim rfl (by decide +kernel)

end Radial
end Hex.Honey
