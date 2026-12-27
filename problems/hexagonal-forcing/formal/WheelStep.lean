import Entrance
import WheelBegin
import WheelDown
import WheelUp
import WheelLowShort
import WheelLowLong
import WheelHighShort
import WheelHighLong

/-! One centre per step, net cost 36 cells and four forcing vertices
after initialization. Two alternating positions suffice indefinitely. -/
namespace Hex.Honey
open Finset Frontier
namespace WheelLine

variable {p k h j : ℕ}

def Trail (h k j : ℕ) :=
  ∃ P, Ribbon P h k j east false low ∨ Ribbon P h k j west true high

def Finished (h k j : ℕ) := ∃ (P : Patch) (u : Pt), EndPatch P h k j u

theorem begin_path (a : Entrance h k) : Trail (h+38) (k+4) 1 := by
  obtain ⟨P,s⟩ := a
  rw [show h+38=h+40-2 by omega]
  exact ⟨_,.inl (s.more Begin.result first (Begin.mesh.toLayout.band Begin.band)
    (u:=(0,0)) Begin.centre (by decide))⟩

theorem continue_path (a : Trail h k j) : Trail (h+36) (k+4) (j+1) := by
  rw [show h+36=h+38-2 by omega]
  obtain ⟨P,w|w⟩ := a
  · exact ⟨_,.inr (w.more Down.result second (Down.mesh.toLayout.band Down.band)
      (u:=(6,-4)) Down.centre (by decide))⟩
  have t := w.more Up.result third (Up.mesh.toLayout.band Up.band)
    (u:=(10,-2)) Up.centre (by decide)
  exact ⟨_,.inl (t.slide (-10,2) (F:=low) fun _ m => m)⟩

theorem trail (s : 3 ≤ p) (g : 0 < j) :
    Trail (H p+36*j+2) (p+4*j) j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : j=0
    · subst j
      simpa only [Nat.mul_one,Nat.add_assoc] using begin_path (prefix_exists s)
    have t := continue_path (ih (by omega))
    rwa [show H p+36*(j+1)+2=H p+36*j+2+36 by omega,
      show p+4*(j+1)=p+4*j+4 by omega]

theorem short_end (a : Trail h k j) : Finished (h+16) (k+2) j := by
  rw [show h+16=h+18-2 by omega]
  obtain ⟨P,w|w⟩ := a
  · exact ⟨_,(8,-5),w.end_at LowShort.result (by intro p m;unfold low at m;omega)
      (Layout.exit_ok LowShort.edge) LowShort.pair⟩
  exact ⟨_,(13,-3),w.end_at HighShort.result (by intro p m;unfold high at m;omega)
    (Layout.exit_ok HighShort.edge) HighShort.pair⟩

theorem long_end (a : Trail h k j) : Finished (h+33) (k+4) j := by
  rw [show h+33=h+35-2 by omega]
  obtain ⟨P,w|w⟩ := a
  · exact ⟨_,(10,0),w.end_at LowLong.result (by intro p m;unfold low at m;omega)
      (Layout.exit_ok LowLong.edge) LowLong.pair⟩
  exact ⟨_,(18,-5),w.end_at HighLong.result (by intro p m;unfold high at m;omega)
    (Layout.exit_ok HighLong.edge) HighLong.pair⟩

theorem regular (g : 0 < j) (hk : 4*j+5 ≤ k) : Finished (H k+j) k j := by
  have r := (main_result.2.2 k (by omega)).1
  by_cases y : 4*j+7 ≤ k
  · let p := k-4*j-4
    have m : 3 ≤ p := by unfold p;omega
    have d : k=p+4*j+4 := by unfold p;omega
    have e := (main_result.2.2 p m).1
    have z : H k+j=H p+36*j+2+33 := by omega
    rw [z,d]
    exact long_end (trail m g)
  let p := k-4*j-2
  have m : 3 ≤ p := by unfold p;omega
  have d : k=p+4*j+2 := by unfold p;omega
  have e := (main_result.2.2 p m).1
  have z : H k+j=H p+36*j+2+16 := by
    rcases (show p=3 ∨ p=4 by omega) with h|h <;> omega
  rw [z,d]
  exact short_end (trail m g)

end WheelLine
end Hex.Honey
