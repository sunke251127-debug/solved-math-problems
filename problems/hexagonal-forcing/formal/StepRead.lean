import StepAll

/-! Sharp uncertainty tolerance for reconstruction from a possibly inaccurate integer count. -/
namespace Hex.Honey.Radial
open Finset Charge Grow
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
variable {k n r z : ℕ} {W L : List ℕ} {A B : Finset Pt}
open Low
open scoped Classical
variable {x y u v d : ℕ}

def Stable (k b : ℕ) : Prop :=
  ∀ A B, JointOptimal A k → JointOptimal B k → ∀ z,
    apart z (frequency A k)≤b → apart z (frequency B k)≤b → frequency A=frequency B

def guessWithin (k b z : ℕ) : Finset (List ℕ) :=
  (words ((k-3)/4+1) ((k-3)%4)).filter fun W => apart z (series (0:ℕ) W)≤b

theorem gap_lower (g : CompleteLaw) (v : T 6=1) (a : 1≤k)
    (i : x ∈ bottoms k) (j : y ∈ bottoms k) (w : x≠y) :
    0<smallestStep k ∧ smallestStep k≤apart x y := by
  have d : apart x y ∈ bottomSteps k := ⟨_,arrange_ok i j (apart_pos.mpr w) rfl⟩
  have u : smallestStep k≠0 := by
    intro e
    rw [empty_steps g v a e] at d
    contradiction
  exact ⟨Nat.pos_of_ne_zero u,(least_step g a u).1.2 d⟩

theorem robust (g : CompleteLaw) (v : T 6=1) (a : 1≤k) (b : ℕ) :
    Stable k b ↔ smallestStep k=0 ∨ 2*b<smallestStep k := by
  constructor
  · intro h
    by_contra! f
    obtain ⟨⟨x,y⟩,u,w,l,z⟩ := (least_step g a f.1).1.1
    change x<y at l
    change y-x=smallestStep k at z
    obtain ⟨A,t,q⟩ := u
    obtain ⟨B,r,s⟩ := w
    change frequency A k=x at q
    change frequency B k=y at s
    have d := h A B t r (x+(y-x)/2) (by unfold apart;omega) (by unfold apart;omega)
    have := congrFun d k
    omega
  intro p A B u w z m t
  apply (across_bottom g v a u w).mp
  by_contra q
  have h := gap_lower g v a (x:=frequency A k) (y:=frequency B k) ⟨A,u,rfl⟩ ⟨B,w,rfl⟩ q
  unfold apart at *
  omega

theorem recover_near (g : CompleteLaw) (v : T 6=1) (h : 7≤k) (a : JointOptimal A k)
    (b : ℕ) (p : smallestStep k=0 ∨ 2*b<smallestStep k)
    (f : apart z (frequency A k)≤b) : guessWithin k b z=guess k (frequency A k) := by
  ext W
  rw [guessWithin,mem_filter,guess_mem,word_bottom]
  refine and_congr_right fun w => ⟨fun s => ?_,fun s => by rw [s];exact f⟩
  obtain ⟨B,u,e⟩ := (g k h).realize W w
  rw [← word_bottom k,← e] at s ⊢
  exact congrFun (((robust g v (by omega) b).mpr p) B A u a z s f) k

end Hex.Honey.Radial
