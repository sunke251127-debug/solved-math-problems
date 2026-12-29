import TrineAppend
import StringB00

/-! Iterating the 35-cell attachment on the right preserves the
entire old prefix and the extremal forcing number. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {P Q R : Patch} {h k u l n : ℕ} {o p q : Pt} {G : V → Prop}

theorem FirstTile.replicate (a : FirstTile h k P o) (n : ℕ) :
    ∃ R p, FirstTile (h+35*n) (k+4*n) R p ∧ RightExtension P o R p := by
  induction n with
  | zero => exact ⟨P,o,a,RightExtension.refl⟩
  | succ n ih =>
    obtain ⟨Q,q,b,c⟩ := ih
    obtain ⟨U,L,_,d⟩ := Series.StringB00.result
    obtain ⟨S,s,e,f⟩ := b.append_right d
    rw [Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc]
    exact ⟨S,s,e,c.trans f⟩

theorem FirstTile.extend_minimal (a : FirstTile h k P o) (hk : 3≤k) (sz : h=H k) (n : ℕ) :
    ∃ D : World, Optimal D.A (k+4*n) ∧ ∃ p, RightExtension P o D.patch p := by
  obtain ⟨Q,p,b,c⟩ := a.replicate n
  obtain ⟨A,_,e,f⟩ := b.disk.flat
  have size : h+35*n=H (k+4*n) := by
    rw [sz,formula,formula]
    unfold sizeFormula
    split_ifs <;> omega
  change Q.C=areaOf A at e
  let D : World := ⟨A,Q.M,f,by
    change Perfect ⟨areaOf A,Q.M⟩
    rw [← e]
    exact b.perfect⟩
  have y : Q=D.patch := congrArg (fun a => Patch.mk a Q.M) e
  exact ⟨D,b.attains e (by omega) size,p,y ▸ c⟩

end Hex.Honey
