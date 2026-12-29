import CentralLeg
import EightLeaf

/-! All middle-eight minimizers occur in the seven nonempty central tables. Both long arms use the existing order-eleven lists. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

theorem middle_size12 (a : Optimal D.A 12) (m : D.Tree12 j .middle8) :
    D.target j=4 ∧ Optimal (D.clip j) 4 ∧ (D.clip j).card=31 ∧ (D.joint j).card=2 := by
  have h := (D.one_root (n:=2) (by decide) a m.gap).2.2.2.2.1
  have q : (D.figures j).q=8 := (congrArg Prod.fst m.code).symm
  obtain ⟨u,l⟩ := D.optimal_eight (by decide) a m.gap q h
  exact ⟨u,l,l.2.2.2.trans (by rw [formula];decide),(congrArg Prod.snd m.code).symm⟩

variable {A : List Pt} {L : List Seat} {Z : Stock}
variable {c : Bool} {F : Chart c} {s f : Seat}

theorem centre_side12 (a : Optimal D.A 12) (z : D.Binary) (x : D.Leg j t 0 D.StandardSix)
    (o : D.Display j t F s) :
    ∃ X ∈ addW, x.cells=(turned s X).toFinset.image F.f := by
  have y := six_leaf D (by decide) a x.edge.own x.leaf.1
  exact x.in_frame z (D.trim_optimal (by decide) a t) o
    (x.represents (by decide) a y add6_checked spurW) addW_checked

theorem centre_layout12 (a : Optimal D.A 12) (z : D.Binary)
    (m : D.Tree12 j .middle8) (x : D.Leg j t 0 D.StandardSix) (y : D.Leg j u 0 D.StandardSix)
    (ne : t ≠ u) (E : D.clip j=A.toFinset.image F.f)
    (o : D.Display j t F s) (q : D.Display j u F f)
    (l : JoinsAt Z A s f addW addW) : Within Z D.A := by
  obtain ⟨X,ix,g⟩ := D.centre_side12 a z x o
  obtain ⟨Y,iy,d⟩ := D.centre_side12 a z y q
  have dx : Apart (A.toFinset \ (Seat.cap s).toFinset) (turned s X).toFinset := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,← E,← o.2,← g]
    exact x.away z
  have dy : Apart (A.toFinset \ (Seat.cap f).toFinset) (turned f Y).toFinset := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,← E,← q.2,← d]
    exact y.away z
  have both := x.separate y z ne
  rw [g,d] at both
  obtain ⟨C,r,t⟩ := l _ ix dx _ iy dy (Apart.back F both)
  have all := x.all (p:=1) y (by decide) a rfl (by decide) ((D.middle_size12 a m).2.2.1) z ne
  exact ⟨C,r,t.trans ⟨c,F,by rw [all,E,g,d,image_union,image_union]⟩⟩

theorem centre_seats12 (a : Optimal D.A 12) (z : D.Binary) (m : D.Tree12 j .middle8)
    (E : D.clip j=A.toFinset.image F.f)
    (o : ∀ i ∈ D.joint j, ∃ s ∈ L, D.Display j i F s)
    (l : TwoSeats A L addW Z) : Within Z D.A := by
  obtain ⟨t,u,ne,h⟩ := Finset.card_eq_two.mp (D.middle_size12 a m).2.2.2
  have x : t ∈ D.joint j := by rw [h];simp
  have y : u ∈ D.joint j := by rw [h];simp
  obtain ⟨s,h₀,h₁⟩ := o _ x
  obtain ⟨f,h₂,h₃⟩ := o _ y
  obtain ⟨_,_,U,ds,df,eq,v⟩ := l _ h₀ _ h₂ (D.displayed_ne h₁ h₃ ne)
  have im : D.clip j=A.toFinset.image (F.comp U.chart).f := by
    change D.clip j=A.toFinset.image (F.f ∘ U.chart.f)
    have b := same_iff.mp eq
    rw [map_list] at b
    rw [E,← image_image,funext U.action,b]
  obtain ⟨x'⟩ := D.central_leg a m x
  obtain ⟨y'⟩ := D.central_leg a m y
  exact D.centre_layout12 a z m x' y' ne im (D.show_move h₁ ds) (D.show_move h₃ df) v

end Hex.Honey.World
