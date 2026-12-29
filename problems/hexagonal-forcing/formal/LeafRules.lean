import PricePair
import TailsJ6
import TailsJ8

/-! Read the port of a joint leaf from the cell certificate for its fee. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k d e : ℕ}
set_option maxHeartbeats 1600000

variable {X Y B C P Q Z : Stock}

def FeeRule (d : ℕ) (B : Stock) : Prop :=
  ∀ (W : World) ⦃k : ℕ⦄ ⦃i : W.Area⦄ ⦃t : W.Gate⦄, 3≤k → Optimal W.A k →
    W.LeafFee i d → t ∈ W.joint i → W.BranchList i t B

theorem short_side : FeeRule 0 branchJ6 := by
  intro W k i t h a u m
  have y := (W.leaf_rates h a u).2.2
  have z := (W.standard_away h a u.fee_eq).resolve_left fun w => u.away w.1
  exact W.joint_arm_six h a z ((W.six_cells_iff h a z).mp (by simpa using y.2)) m

theorem next_side : FeeRule 1 branchJ8 := by
  intro W k i t h a u m
  have y := (W.leaf_rates h a u).2.2
  have g : W.gap i=1 := by rw [← W.fee_cast h a,u.fee_eq];rfl
  have z := W.eight_iff h a g y.1 u.site.flat ⟨t,m⟩
  exact W.joint_arm_eight h a g y.1 u.site.flat (z.mp y.2) m

theorem ten_cut (hk : 3≤k) (a : Optimal D.A k) (u : D.LeafFee i 2) :
    Within tenBank (D.clip i) := by
  obtain ⟨z,m,_,l⟩ := D.leaf_rates hk a u
  have o := D.clipped_optimal (i:=i) (p:=5) hk a (by decide) m (by rw [z,formula];decide)
  rw [tenBank,complete5.2.2.covers]
  refine ⟨o,?_⟩
  rwa [complete5.2.1,← D.clip_mass (D.optimal_compact hk a i)]

theorem dozen_cut (s : SingleSix) (hk : 3≤k) (a : Optimal D.A k) (u : D.LeafFee i 3) :
    Within dozenBank (D.clip i) := by
  obtain ⟨z,m,_,l⟩ := D.leaf_rates hk a u
  have o := D.clipped_optimal (i:=i) (p:=6) hk a (by decide) m (by rw [z,formula];decide)
  rw [dozenBank,(joint_six_of s).covers]
  refine ⟨o,?_⟩
  rwa [J_six_of s,← D.clip_mass (D.optimal_compact hk a i)]

def CoversPrice (d e : ℕ) (Z : Stock) : Prop :=
  ∀ (W : World) ⦃k : ℕ⦄, k=7+d+e → k≤10 → Optimal W.A k → W.PricePair d e → Within Z W.A

theorem frame_price (l : FeeRule d B) (r : FeeRule e C) (x : TailList B P) (y : TailList C Q)
    (v : ∀ p : Seat, p=postB ∨ p=postC → JoinsAt Z hubCells postA p P Q) :
    CoversPrice d e Z := by
  intro W k z u a h
  have hk : 3≤k := by omega
  obtain ⟨j,i,r',t,g,b,m,n,o,f,s⟩ := h
  have d : t ≠ g := by rintro rfl;exact o rfl
  obtain ⟨p,c,F,ch,jf,lf,rf⟩ := W.hub_form hk a b m.parent n.parent o
  exact W.fork_in_frame (W.trim_optimal hk a t) (W.trim_optimal hk a g) m n d
    (W.span_pair hk a z u b m n d f s)
    (l W hk a f (by simp [m.own])) (r W hk a s (by simp [n.own])) x y
    jf lf rf (v p ch)

end Hex.Honey.World
