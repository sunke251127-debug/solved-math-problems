import TenModels
import SignedCounts

/-! The full conjugacy spectrum has the same cardinalities and least period as the sign-refined spectrum. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

variable {r : ℕ} {s e : Bool} {p q : Pt}

def liftLabel (k : ℕ) (u : ℕ × Bool × Bool) : Label :=
  (u.1,u.2.1,u.2.2,decide (u.1=2 ∧ ¬(k=2 ∨ k%8=1 ∨ k%8=4 ∨ k%8=6 ∨ k%8=7)))

theorem lift_injective (k : ℕ) : Function.Injective (liftLabel k) := by
  rintro ⟨i,b,s⟩ ⟨j,c,t⟩ h
  simp [liftLabel] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1)

theorem project_menu (l : 1≤k) : (∃ e, (r,b,s,e) ∈ menu k) ↔ HasDetail k r b s := by
  simp only [menu_iff l,grid_spectrum l,detailed_spectrum l,GridOrders]
  constructor
  · rintro ⟨_,w,_⟩
    exact w
  intro h
  exact ⟨decide (r=2 ∧ ¬IsHalfTurn.FaceOrder k),h,decide_eq_true_iff⟩

theorem menu_image (l : 1≤k) : menu k=(details k).image (liftLabel k) := by
  ext z
  obtain ⟨r,b,s,e⟩ := z
  rw [menu_iff l,grid_spectrum l,mem_image]
  constructor
  · rintro ⟨h,v⟩
    refine ⟨(r,b,s),(detail_listed l).mpr ((detailed_spectrum l).mpr h),?_⟩
    unfold IsHalfTurn.FaceOrder at v
    have w : decide (r=2 ∧ ¬(k=2 ∨ k%8=1 ∨ k%8=4 ∨ k%8=6 ∨ k%8=7))=e := by
      cases e <;> simp at v ⊢ <;> exact v
    exact congrArg (fun a => (r,b,s,a)) w
  rintro ⟨⟨n,c,t⟩,m,y⟩
  simp only [liftLabel,Prod.mk.injEq] at y
  obtain ⟨rfl,rfl,rfl,rfl⟩ := y
  exact ⟨(detailed_spectrum l).mp ((detail_listed l).mp m),decide_eq_true_iff⟩

theorem same_counts (l : 1≤k) : (menu k).card=(details k).card := by
  rw [menu_image l,card_image_of_injective _ (lift_injective k)]

theorem seven_models (l : 1≤k) : (menu k).card=7 ↔ k%24=6 := by
  rw [same_counts l,seven_signs l]

theorem menu_periods (m p : ℕ) (h : 0<p) :
    (∀ k, m≤k → menu (k+p)=menu k) ↔ 5≤m ∧ 48 ∣ p := by
  constructor
  · intro v
    have y : SignRepeats (max m 1) p := by
      intro k t r b s
      rw [← project_menu (by omega : 1≤k+p),← project_menu (by omega : 1≤k),v k (by omega)]
    have := (sign_periods _ _ h).mp y
    omega
  rintro ⟨u,v⟩ k t
  have x : 1≤k+p := by omega
  have y : 1≤k := by omega
  have w := (sign_periods _ _ h).mpr ⟨u,v⟩ k t
  ext z
  obtain ⟨r,b,s,e⟩ := z
  rw [menu_iff x,menu_iff y,grid_spectrum x,grid_spectrum y,GridOrders,GridOrders,
    ← detailed_spectrum x,← detailed_spectrum y,w]
  have z : IsHalfTurn.FaceOrder (k+p) ↔ IsHalfTurn.FaceOrder k := by
    unfold IsHalfTurn.FaceOrder
    omega
  simp only [z]

end PointGroup

end Hex.Honey
