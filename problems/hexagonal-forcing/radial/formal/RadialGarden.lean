import RadialEntry

/-! All new readings outside the original windows separate into a sum over unlabelled arm lengths. The original windows only see their own loads. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {G : List Pose}

structure Base (A : Finset Pt) (G : List Pose) (k : ℕ) : Prop where
  plan : Plan A G k
  marks : ∀ g ∈ G, Bare A g

def reserve (E : Growth) : Loads := E.map (fun b => (tip b.1,35*b.2))

theorem reserve_size (E : Growth) : loadSize (reserve E)=35*volume E := by
  induction E with
  | nil => simp [loadSize,reserve,volume]
  | cons b E ih =>
    cases b
    simp only [loadSize,reserve,volume,List.map_cons,List.sum_cons,mul_add] at ih ⊢
    rw [ih]

noncomputable def balance (L : List ℕ) (H : ℕ) (t : Gauge) :=
  (L.map (fun n => addition n H t)).sum

theorem Base.grow (c : Base A (g::G) k) (n : ℕ) :
    Base (A ∪ ray g n) G (k+4*n) := by
  refine ⟨c.plan.next n,?_⟩
  intro u v
  have b := c.plan.dock n
  have h := c.marks u (List.mem_cons_of_mem g v)
  have a := c.plan.sub (List.mem_cons_of_mem g v)
  have d := (List.pairwise_cons.mp c.plan.pair).1 _ v
  have e : tip g ∉ (outlet u).area := fun t => disjoint_left.mp d.1.disj (tip_in _) t
  unfold Bare
  rw [← c.plan.union,b.close a e]
  exact h

theorem Base.live {E : Growth} (c : Base A (g::E.map Prod.fst) k) :
    OnBoard (A \ (outlet g).area) (reserve E) := by
  intro r m
  obtain ⟨u,b,rfl⟩ := List.mem_map.mp m
  have h : u.1 ∈ E.map Prod.fst := List.mem_map.mpr ⟨u,b,rfl⟩
  have i := tip_in u.1
  have d := (List.pairwise_cons.mp c.plan.pair).1 _ h
  exact mem_sdiff.mpr ⟨c.plan.sub (List.mem_cons_of_mem g h) i,
    fun q => disjoint_left.mp d.1.disj q i⟩

theorem Base.evaluate {E : Growth} (c : Base A (E.map Prod.fst) k)
    (t : Gauge) (a : LinearPair t) :
    value (garden A E) [] t =
      value A (reserve E) t + balance (E.map Prod.snd) (A.card+35*volume E) t := by
  induction E generalizing A k with
  | nil => simp [garden,reserve,balance]
  | cons pair E ih =>
    rcases pair with ⟨g,n⟩
    change Base A (g::E.map Prod.fst) k at c
    have b := c.grow n
    have z := c.plan.at_once (c.marks g List.mem_cons_self) c.live t a n
    have e := c.plan.clear g List.mem_cons_self n
    have d := disjoint_patch (arm_credit g n).clear e
    have v : volume ((g,n)::E)=n+volume E := by simp [volume]
    rw [garden,ih b,z,card_union_of_disjoint d,ray_size,reserve_size,v,mul_add,
      ← add_assoc]
    simp only [balance,List.map_cons,List.sum_cons,reserve]
    exact add_assoc _ _ _

end Radial
end Hex.Honey
