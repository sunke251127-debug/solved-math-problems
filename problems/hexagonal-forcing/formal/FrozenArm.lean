import EvenArms
import FrozenFrame

/-! Each completely absorbed arm contributes a lower bound using four
integers. A negative edge costs one unit of slack and accounts for one
odd unit of length despite its negative valence. -/
namespace Hex.Honey.Branch

def invoice (a o b h : ℕ) := 2^a*48^o*18^b*(X h).off

theorem combine_invoice (a o b h c p d j : ℕ) :
    invoice (a+c) (o+p) (b+d) (h+j) ≤ invoice a o b h * invoice c p d j := by
  simp only [invoice,pow_add]
  exact (Nat.mul_le_mul_left _ (merge_X h j).1).trans_eq (by ring)

theorem add_invoice (a o b h c : ℕ) :
    invoice (a+c) o b h = 2^c*invoice a o b h := by
  rw [invoice,invoice,pow_add]
  ring

end Hex.Honey.Branch

namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


def Packet (i : D.Area) (t : D.Gate) (d : D.Gate → Mark) :=
  ∃ a o b h : ℕ, D.fee i=a+b ∧ D.valence i t+(b:ℤ)=(o:ℤ) ∧
    1+(∑ u ∈ (D.joint i).erase t, (d u).length)=2*h+o+b ∧
    invoice a o b h ≤ (D.reply i t (D.weights d ((D.joint i).erase t))).off

theorem negative_packet (a : D.FrozenFrame r) (y : i≠r)
    (p : t ∈ D.joint i) (e : D.valence i t<0) (z : D.InOrder i t d)
    (q : ∀ u ∈ (D.joint i).erase t, 0≤D.valence i u ∧ D.valence i u≤1) :
    D.Packet i t d := by
  obtain ⟨v,f,c⟩ := a.minus i y t p e
  let W := (D.joint i).erase t
  let H := ∑ u ∈ W, (d u).height
  let O := ∑ u ∈ W, (d u).odd.toNat
  have j : (∑ u ∈ D.joint i, D.debit i u)=2+(O:ℤ) := by
    have u (x) (m : x ∈ W) : D.debit i x=((d x).odd.toNat:ℤ) := by
      have h := q _ m
      have b := (z _ m).2
      unfold debit
      cases hm : (d x).odd <;> simp [hm] at b ⊢ <;> omega
    rw [← add_sum_erase _ _ p,sum_congr rfl u,← Nat.cast_sum]
    exact congrArg (fun n => n+(O:ℤ)) (show D.debit i t=2 by rw [debit,v];decide)
  have length : (∑ u ∈ W, (d u).length)=2*H+O := by
    simp only [Mark.length,sum_add_distrib,← mul_sum,H,O]
  have low := D.frozen_floor p d
  change (D.cold i).card*(48^O*(X H).off) ≤ _ at low
  rcases c with ⟨u,l⟩|⟨u,l⟩
  · have g : O=0 := by omega
    refine ⟨0,0,1,H,f,by omega,?_,?_⟩
    · rw [length,g]
      omega
    simpa only [invoice,pow_zero,pow_one,one_mul] using (D.even_reply p z g l)
  have g : O=2 := by omega
  rw [g] at low
  refine ⟨0,0,1,H+1,f,by omega,?_,?_⟩
  · rw [length,g]
    omega
  have b := (Nat.mul_le_mul_right _ l).trans low
  have := (scale_X H).2
  simp only [invoice,pow_zero,pow_one,one_mul]
  omega

theorem make_packet (a : D.FrozenFrame r) (y : i≠r)
    (p : t ∈ D.joint i) (z : D.InOrder i t d)
    (q : ∀ u ∈ (D.joint i).erase t, 0≤D.valence i u ∧ D.valence i u≤1) :
    D.Packet i t d := by
  by_cases j : D.valence i t<0
  · exact D.negative_packet a y p j z q
  have h (u) (v : u ∈ D.joint i) : 0≤D.valence i u := by
    by_cases e : u=t
    · subst u
      omega
    exact (q u (mem_erase.mpr ⟨e,v⟩)).1
  obtain ⟨w,e,l,m⟩ := a.pass i y h t p d z
  refine ⟨D.fee i,w.odd.toNat,0,w.height,rfl,?_,?_,?_⟩
  · have := a.upper _ _ p
    have v := h _ p
    cases u : w.odd <;> simp [u] at l ⊢ <;> omega
  · exact e.symm
  rw [invoice,pow_zero,mul_one,mul_assoc]
  exact (Nat.mul_le_mul_left _ (off_floor w)).trans m.lower.1

end Hex.Honey.World
