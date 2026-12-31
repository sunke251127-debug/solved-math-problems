import TideScale

/-! A modular test for every integral grading. Necessity uses actual optimal diagrams at arbitrarily large orders, not just a formal list of candidate profiles. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores.Grading
open Grow.Rooms World
variable {D E : World} {r d l v j n b : ℕ}

variable {m u : Mode} {s : Scale}

def Separates (s : Scale) : Prop :=
  ∀ ⦃D E : World⦄ ⦃k j : ℕ⦄, 3≤k → Optimal D.A k → 3≤j → Optimal E.A j →
    points s D.A=points s E.A → k=j ∧ tag D k=tag E j

def symbol (s : Scale) (m : Mode) := origin s m % pitch s

def Test (s : Scale) := pitch s≠0 ∧ (modes.map (symbol s)).Nodup

instance (s : Scale) : Decidable (Test s) := by unfold Test; infer_instance

theorem sound (p : Test s) : Separates s := by
  intro D E k j hk a hj b e
  rw [affine hk a,affine hj b] at e
  have f := congrArg (fun z => z % pitch s) e
  simp only [line,Int.add_mul_emod_self_right] at f
  have g := List.inj_on_of_nodup_map p.2 (listed hk a) (listed hj b) f
  have u : ((k-3)/4:ℕ)=(j-3)/4 := by
    rw [line,line,g] at e
    exact Int.ofNat_inj.mp (mul_right_cancel₀ p.1 (add_left_cancel e))
  exact ⟨(floor_step hk D).symm.trans (by rw [u,g,floor_step hj]),g⟩

theorem Separates.progress (p : Separates s) (h : m ∈ modes) (e : u ∈ modes)
    (b : 3≤n) (w : 3≤j) (z : line s n m=line s j u) : n=j ∧ m=u := by
  obtain ⟨D,a,x,c⟩ := line_realized h b s
  obtain ⟨E,f,y,g⟩ := line_realized e w s
  obtain ⟨r,l⟩ := p (by unfold order;omega) a (by unfold order;omega) f (c.trans (z.trans g.symm))
  exact ⟨(order_div h n).symm.trans (by rw [r,order_div e]),x.symm.trans (l.trans y)⟩

theorem lines_cross (e : symbol s m=symbol s u) :
    ∃ n j : ℕ, 3≤n ∧ 3≤j ∧ line s n m=line s j u := by
  unfold symbol at e
  let z := origin s u / pitch s - origin s m / pitch s
  refine ⟨3+z.toNat,3+(-z).toNat,by omega,by omega,?_⟩
  have h : ((3+z.toNat:ℕ):ℤ)-((3+(-z).toNat:ℕ):ℤ)=z := by omega
  have q : origin s u-origin s m=z*pitch s := by
    unfold z
    rw [sub_mul,mul_comm (_ / _),mul_comm (origin s m / _)]
    have a := Int.emod_add_mul_ediv (origin s m) (pitch s)
    have b := Int.emod_add_mul_ediv (origin s u) (pitch s)
    omega
  rw [← h,sub_mul] at q
  unfold line
  omega

theorem complete (p : Separates s) : Test s := by
  constructor
  · intro z
    have h : (0,0,0,0) ∈ modes := by decide
    have v := p.progress h h (by decide : 3≤3) (by decide : 3≤4) (by simp [line,z])
    exact (by decide : (3:ℕ)≠4) v.1
  refine List.Nodup.map_on ?_ (by decide : modes.Nodup)
  intro x h y e r
  obtain ⟨n,j,l,b,z⟩ := lines_cross r
  exact (p.progress h e l b z).2

theorem scale_test : Separates s ↔ Test s := ⟨complete,sound⟩

end Shores.Grading

end Hex.Honey
