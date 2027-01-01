import TwigServe

/-! Four sockets suffice for all nine rooted profiles with five vertices. -/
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

theorem serves5 {b0 b1 b2 b3 : Bay} (s0 : Offers b0 4) (s1 : Offers b1 2) (s2 : Offers b2 1) (s3 : Offers b3 1) :
    Serves [b0,b1,b2,b3] 5 := by
  have p := serves4 (s0.down (show 3≤4 by decide)) (s1.down (show 1≤2 by decide)) s2
  apply (p.extend b3).next
  intro L h
  simp only [menu,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Request.cons (s0.hit 1 [] (by decide) (by decide))
        (Request.cons (s1.hit 1 [] (by decide) (by decide))
        (Request.cons (s2.hit 1 [] (by decide) (by decide))
        (Request.cons (s3.hit 1 [] (by decide) (by decide))
        Request.nil)))).trim rfl (by decide +kernel)
  · exact (Request.cons (s0.hit 2 [1] (by decide) (by decide))
        (Request.cons (s1.hit 1 [] (by decide) (by decide))
        (Request.cons (s2.hit 1 [] (by decide) (by decide))
        (Request.push b3 Request.nil)))).trim rfl (by decide +kernel)
  · exact (Request.cons (s0.hit 3 [1,1] (by decide) (by decide))
        (Request.cons (s1.hit 1 [] (by decide) (by decide))
        (Request.push b2 (Request.push b3 Request.nil)))).trim rfl (by decide +kernel)
  · exact (Request.cons (s0.hit 4 [1,1,1] (by decide) (by decide))
        (Request.push b1 (Request.push b2 (Request.push b3 Request.nil)))).trim rfl (by decide +kernel)
  · exact (Request.cons (s0.hit 2 [1] (by decide) (by decide))
        (Request.cons (s1.hit 2 [1] (by decide) (by decide))
        (Request.push b2 (Request.push b3 Request.nil)))).trim rfl (by decide +kernel)
  · exact (Request.cons (s0.hit 3 [1,2] (by decide) (by decide))
        (Request.cons (s1.hit 1 [] (by decide) (by decide))
        (Request.push b2 (Request.push b3 Request.nil)))).trim rfl (by decide +kernel)
  · exact (Request.cons (s0.hit 4 [1,1,2] (by decide) (by decide))
        (Request.push b1 (Request.push b2 (Request.push b3 Request.nil)))).trim rfl (by decide +kernel)
  · exact (Request.cons (s0.hit 4 [1,1,3] (by decide) (by decide))
        (Request.push b1 (Request.push b2 (Request.push b3 Request.nil)))).trim rfl (by decide +kernel)
  · exact (Request.cons (s0.hit 4 [1,2,3] (by decide) (by decide))
        (Request.push b1 (Request.push b2 (Request.push b3 Request.nil)))).trim rfl (by decide +kernel)

end Radial
end Hex.Honey
