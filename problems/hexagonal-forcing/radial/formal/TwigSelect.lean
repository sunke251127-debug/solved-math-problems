import TwigServeFive

/-! A restricted menu of root sizes five and six. Every entry carries an explicit decomposition into the smaller reservations. -/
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

def selected (i : ℕ) :=
  if i=5 then [[1,1,1,2],[1,1,1,3],[1,1,2,3]]
  else if i=6 then [[1,1,1,1,2],[1,1,1,1,3],[1,1,1,1,4],[1,1,1,2,2],[1,1,1,2,3],[1,1,1,2,4],[1,1,1,3,4],[1,1,2,2,3],[1,1,2,3,4]]
  else menu i

def Supplies (J : List Bay) (m : ℕ) :=
  ∀ i, i≤m → ∀ L ∈ selected i, Trim J i (↑L)

variable {J : List Bay}

theorem Serves.reduceMenu (s : Serves J n) : Supplies J n := by
  intro i h L u
  refine s i h L ?_
  by_cases e : i=5
  · subst i
    exact (show ∀ q ∈ selected 5, q ∈ menu 5 by decide) _ u
  by_cases e' : i=6
  · subst i
    exact (show ∀ q ∈ selected 6, q ∈ menu 6 by decide) _ u
  simpa [selected,e,e'] using u

theorem Serves.boost (s : Serves J n)
    (v : ∀ L ∈ selected (n+1), Trim J (n+1) (↑L)) : Supplies J (n+1) := by
  intro i h
  by_cases e : i=n+1
  · subst i
    exact v
  exact s.reduceMenu _ (by omega)

theorem bonus3 {b0 b1 b2 : Bay}
    (s0 : Offers b0 3) (s1 : Offers b1 1) (s2 : Offers b2 1) :
    Supplies [b0,b1,b2] 5 := by
  apply (serves4 s0 s1 s2).boost
  intro L h
  change L ∈ ([[1,1,1,2],[1,1,1,3],[1,1,2,3]] : List (List ℕ)) at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact (Request.cons (s0.hit 2 [1] (by decide) (by decide))
        (Request.cons (s1.hit 1 [] (by decide) (by decide))
        (Request.cons (s2.hit 1 [] (by decide) (by decide))
        Request.nil))).trim rfl (by decide +kernel)
  · exact (Request.cons (s0.hit 3 [1,1] (by decide) (by decide))
        (Request.push b1 (Request.cons (s2.hit 1 [] (by decide) (by decide))
        Request.nil))).trim rfl (by decide +kernel)
  exact (Request.cons (s0.hit 3 [1,2] (by decide) (by decide))
        (Request.push b1 (Request.cons (s2.hit 1 [] (by decide) (by decide))
        Request.nil))).trim rfl (by decide +kernel)

theorem bonus4 {b0 b1 b2 b3 : Bay}
    (s0 : Offers b0 4) (s1 : Offers b1 2) (s2 : Offers b2 1) (s3 : Offers b3 1) :
    Supplies [b0,b1,b2,b3] 6 := by
  apply (serves5 s0 s1 s2 s3).boost
  intro L h
  change L ∈ ([[1,1,1,1,2],[1,1,1,1,3],[1,1,1,1,4],[1,1,1,2,2],[1,1,1,2,3],[1,1,1,2,4],[1,1,1,3,4],[1,1,2,2,3],[1,1,2,3,4]] : List (List ℕ)) at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Request.cons (s0.hit 1 [] (by decide) (by decide))
        (Request.cons (s1.hit 2 [1] (by decide) (by decide))
        (Request.cons (s2.hit 1 [] (by decide) (by decide))
        (Request.cons (s3.hit 1 [] (by decide) (by decide))
        Request.nil)))).trim rfl (by decide +kernel)
  · exact (Request.cons (s0.hit 3 [1,1] (by decide) (by decide))
        (Request.push b1 (Request.cons (s2.hit 1 [] (by decide) (by decide))
        (Request.cons (s3.hit 1 [] (by decide) (by decide))
        Request.nil)))).trim rfl (by decide +kernel)
  · exact (Request.cons (s0.hit 4 [1,1,1] (by decide) (by decide))
        (Request.push b1 (Request.push b2 (Request.cons (s3.hit 1 [] (by decide) (by decide))
        Request.nil)))).trim rfl (by decide +kernel)
  · exact (Request.cons (s0.hit 2 [1] (by decide) (by decide))
        (Request.cons (s1.hit 2 [1] (by decide) (by decide))
        (Request.push b2 (Request.cons (s3.hit 1 [] (by decide) (by decide))
        Request.nil)))).trim rfl (by decide +kernel)
  · exact (Request.cons (s0.hit 3 [1,1] (by decide) (by decide))
        (Request.cons (s1.hit 2 [1] (by decide) (by decide))
        (Request.push b2 (Request.push b3 Request.nil)))).trim rfl (by decide +kernel)
  · exact (Request.cons (s0.hit 4 [1,1,2] (by decide) (by decide))
        (Request.push b1 (Request.push b2 (Request.cons (s3.hit 1 [] (by decide) (by decide))
        Request.nil)))).trim rfl (by decide +kernel)
  · exact (Request.cons (s0.hit 4 [1,1,3] (by decide) (by decide))
        (Request.push b1 (Request.push b2 (Request.cons (s3.hit 1 [] (by decide) (by decide))
        Request.nil)))).trim rfl (by decide +kernel)
  · exact (Request.cons (s0.hit 3 [1,2] (by decide) (by decide))
        (Request.cons (s1.hit 2 [1] (by decide) (by decide))
        (Request.push b2 (Request.push b3 Request.nil)))).trim rfl (by decide +kernel)
  exact (Request.cons (s0.hit 4 [1,2,3] (by decide) (by decide))
        (Request.push b1 (Request.push b2 (Request.cons (s3.hit 1 [] (by decide) (by decide))
        Request.nil)))).trim rfl (by decide +kernel)

end Radial
end Hex.Honey
