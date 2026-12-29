import LegMark
import ReviewL3
import ReviewL4
import Spurs3
import Spurs4
import PairTurns

/-! A uniform coverage statement for the two frozen end fees. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j h r : D.Area} {t u v : D.Gate} {k d e p : ℕ}
set_option maxHeartbeats 1000000

variable {A : List Pt} {L : List Seat} {P Q S T W Z : Stock}
variable {c : Bool} {F : Chart c} {s f : Seat}

def LegRule (d : ℕ) (P : Stock) :=
  ∀ (D : World) ⦃k : ℕ⦄ ⦃j : D.Area⦄ ⦃t : D.Gate⦄, 3≤k → Optimal D.A k →
    D.Binary → ∀ x : D.Leg j t d, ∀ ⦃c : Bool⦄ ⦃F : Chart c⦄ ⦃s : Seat⦄,
    D.Display j t F s → ∃ X ∈ P, x.cells=(turned s X).toFinset.image F.f

theorem leg_rule (v : FeeRule d W) (u : TailList W T)
    (b : ∀ s : Seat, s=postB ∨ s=postC → SpurList S T s) (a : TailList S P) :
    LegRule d P := by
  intro D k j t h o g x c F s f
  exact x.in_frame g (D.trim_optimal h o t) f (x.represents h o (v D h o x.leaf (by simp [x.edge.own])) u b) a

theorem short_leg : LegRule 0 addL3 := leg_rule short_side addJ6_checked spur3 addL3_checked
theorem next_leg : LegRule 1 addL4 := leg_rule next_side addJ8_checked spur4 addL4_checked

theorem legs_fit (hk : 3≤k) (a : Optimal D.A k) (w : k=11+d+p+e) (g : d+p+e≤3)
    (b : D.Binary) (x : D.Leg j t d) (y : D.Leg j u e)
    (v : D.LeafFee j p) (n : D.hue t.val ≠ D.hue u.val) (l : LegRule d P) (r : LegRule e Q)
    (E : D.clip j=A.toFinset.image F.f) (o : D.Display j t F s) (q : D.Display j u F f)
    (m : JoinsAt Z A s f P Q) : Within Z D.A := by
  have ne : t ≠ u := fun e => n (congrArg (fun i : D.Gate => D.hue i.val) e)
  obtain ⟨X,ix,z⟩ := l D hk a b x o
  obtain ⟨Y,iy,h⟩ := r D hk a b y q
  have dx : Apart (A.toFinset \ (Seat.cap s).toFinset) (turned s X).toFinset := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,← E,← o.2,← z]
    exact x.away b
  have dy : Apart (A.toFinset \ (Seat.cap f).toFinset) (turned f Y).toFinset := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,← E,← q.2,← h]
    exact y.away b
  have both := x.separate y b ne
  rw [z,h] at both
  obtain ⟨C,m,t⟩ := m _ ix dx _ iy dy (Apart.back F both)
  exact ⟨C,m,t.trans ⟨c,F,by rw [x.all y hk a w g (D.leaf_rates hk a v).1 b ne,E,z,h,image_union,image_union]⟩⟩

theorem seats_fit (hk : 3≤k) (a : Optimal D.A k) (w : k=11+d+p+e) (g : d+p+e≤3)
    (b : D.Binary) (x : D.Leg j t d) (y : D.Leg j u e)
    (v : D.LeafFee j p) (n : D.hue t.val ≠ D.hue u.val) (l : LegRule d P) (r : LegRule e Q)
    (E : D.clip j=A.toFinset.image F.f)
    (o : ∀ i ∈ D.joint j, ∃ s ∈ L, D.Display j i F s)
    (m : FitsCenter A L P Q Z) : Within Z D.A := by
  obtain ⟨s,h₀,h₁⟩ := o _ x.link
  obtain ⟨f,h₂,h₃⟩ := o _ y.link
  have ne := D.shown_opposite (D.optimal_compact hk a j) h₁ h₃ n
  obtain ⟨s',f',U,ds,df,eq,z⟩ := m _ h₀ _ h₂ ne
  have im : D.clip j=A.toFinset.image (F.comp U.chart).f := by
    change D.clip j=A.toFinset.image (F.f ∘ U.chart.f)
    have u := same_iff.mp eq
    rw [map_list] at u
    rw [E,← image_image,funext U.action,u]
  exact D.legs_fit hk a w g b x y v n l r im (D.show_move h₁ ds) (D.show_move h₃ df) z

end Hex.Honey.World
