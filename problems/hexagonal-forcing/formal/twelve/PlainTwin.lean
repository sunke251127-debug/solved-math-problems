import NoForkStrip
import TwinBase2
import TwinBase6

/-! The same two thin pairs that realize the half-turn and exchanging mirror types can be chosen with no ternary terminal. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
variable {D : World} {v n q : ℕ} {s : Bool}

open FourArms ThreeArms RangeProof
variable {S T U X Y Z : Finset Pt}
variable {l z a b c d e f y : ℤ} {fixed : Bool} {h r : ℕ}

def PlainTwin (k : ℕ) :=
  (∃ A, Optimal A k ∧ ShowsMode A 0 0 0 ∧ OnlyHalf A) ∧
  (∃ A, Optimal A k ∧ ShowsMode A 0 0 0 ∧ SingleAxis true A)

theorem wider (v : ProfileBand k A) (l : ∀ p ∈ X, 5≤p.1) (r : ∀ p ∈ Y, p.1≤ -1) :
    ProfileBand k (A ∪ (X ∪ Y)) := by
  have t (p : Pt) (u : p ∈ A ∪ (X ∪ Y)) (a : 0≤p.1) (b : p.1≤4) : p ∈ A := by
    rcases mem_union.mp u with v|v
    · exact v
    rcases mem_union.mp v with v|v
    · have := l _ v
      omega
    have := r _ v
    omega
  exact v.imp (fun s => ⟨s.1,fun p m a b => s.2 p (t p m a b) a b⟩)
    (fun s => ⟨s.1,fun p m a b => s.2 p (t p m a b) a b⟩)

theorem plain_pair (m : Pairs fixed A S k h l z)
    (p : ArmPrice fixed S X true n) (size : X.card=r) (away : Apart (A \ S) X)
    (w : Bounds X a b c d e f) (check : Tests l z a b c d e f)
    (lo : 1≤k+2*n) (ct : h+2*r=H (k+2*n)) (v : ProfileBand (k+2*n) A) : PlainTwin (k+2*n) := by
  have right : ∀ p ∈ X, 5≤p.1 := fun _ i => le_trans check.1 (w.limits _ i).1
  have r₁ : ArmPrice fixed (FourArms.half z S) (FourArms.half z X) false n := by
    have t := p.move (halfPose z)
    have y : IsHalfTurn (halfPose z) := ⟨rfl,rfl⟩
    rw [y.switch] at t
    exact t
  have r₂ : ArmPrice fixed (left S) (left X) false n := p.move leftPose
  have x₁ := attach_pair m.turn p r₁ size
    ((card_image_of_injective _ (halfPose z).injective).trans size) away
    (strip (g:=halfPose z) m.core.sym.2 away) (right_separate right (half_out w check.1 _))
  have x₂ := attach_pair m.mirror p r₂ size
    ((card_image_of_injective _ leftPose.injective).trans size) away
    (strip (g:=leftPose) m.core.sym.1 away) (right_separate right (left_out w check.1))
  have h₁ : across z A X=(across z A X).image (halfPose z).map := by
    change _ = FourArms.half z _
    rw [across,half_union,half_union,m.core.sym.2,half_half,union_comm (FourArms.half z X)]
  have h₂ : FourArms.along A X=(FourArms.along A X).image leftPose.map := by
    change _ = left _
    rw [FourArms.along,left_union,m.core.sym.1,left_both]
  have v₁ := wider v right (half_out w check.1 z)
  have v₂ := wider v right (left_out w check.1)
  have y₁ := strip_zero lo (x₁.close lo ct) v₁ h₁
    (fun i => by rw [half_xy]) (.inr ⟨rfl,rfl⟩) (IsHalfTurn.switch ⟨rfl,rfl⟩)
  have y₂ := strip_zero lo (x₂.close lo ct) v₂ h₂
    (fun i => by rw [left_xy]) (.inl rfl) rfl
  exact ⟨⟨_,x₁.close lo ct,y₁,m.core.turn w check⟩,
    ⟨_,x₂.close lo ct,y₂,⟨(m.core.single w check).1,leftPose,rfl,rfl,h₂⟩⟩⟩

theorem plain_extend (v : Thin A k l z y) (m : 1≤n) (f : ProfileBand k A) : PlainTwin (k+8*n) := by
  have q := v.index
  have h := thin_tests q m
  unfold ThinIndex at q
  obtain ⟨X,b,w⟩ := measured_tail m (by decide : (1:ℤ)≤3) (by omega : z+4≤3+2*y)
  have r := plain_pair (n:=4*n) v.pairs b.cost b.size (b.safe v.line) w h (by omega)
    (by rw [(main_result.2.2 _ (by omega)).1];omega)
    (by simpa only [ProfileBand,show (k+2*(4*n))%8=k%8 by omega] using f)
  rwa [show k+2*(4*n)=k+8*n by omega] at r

theorem twins (hk : 14≤k) (q : k%8=2 ∨ k%8=6) : PlainTwin k := by
  rcases q with q|q
  · have t : ProfileBand 2 Grow.BoxBase2.cells.toFinset :=
      .inl ⟨rfl,by unfold Band;decide +kernel⟩
    have e : 2+8*((k-2)/8)=k := by omega
    exact e ▸ plain_extend (n:=(k-2)/8) Grow.TwinBase2.fast (by omega) t
  have t : ProfileBand 6 Grow.BoxBase6.cells.toFinset :=
    .inr ⟨rfl,by unfold Band;decide +kernel⟩
  have e : 6+8*((k-6)/8)=k := by omega
  exact e ▸ plain_extend (n:=(k-6)/8) Grow.TwinBase6.fast (by omega) t

end Ternary

end Hex.Honey
