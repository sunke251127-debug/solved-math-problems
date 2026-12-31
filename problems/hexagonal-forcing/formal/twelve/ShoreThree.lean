import ShoreFan

/-! An ordered decomposition for every three-region case, including the two equal-leaf rows. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

variable {c l m w : ℕ}

def Plate (i : D.Area) (q b : ℕ) :=
    (D.figures i).q=q ∧ (D.figures i).D=0 ∧ 2*D.gap i+6=(q:ℤ)+b

theorem read_plate {n : ℕ} (a : Optimal D.A 10) (e : state D i=(c,n,w,l,0)) :
    Plate i l w ∧ (D.clip i).card=c+2*l := by
  obtain ⟨p,_,h,q,d⟩ := (state_iff a).mp e
  rw [demand] at h
  have g := (D.clip_card (D.optimal_compact (by decide) a i)).2
  have y : i.val.card=(D.figures i).x+(D.figures i).y+(D.figures i).z := (D.sector i).area
  rw [← y,p,q] at g
  exact ⟨⟨q,d,by omega⟩,g⟩

def Three (D : World) (c l m : ℕ) :=
  ∃ (j i r : D.Area) (t u : D.Gate), D.JoinAt j i t ∧ D.JoinAt j r u ∧ t≠u ∧
    t ∈ D.zeroPorts j ∧ u ∈ D.zeroPorts j ∧ Plate j c 2 ∧ Plate i l 0 ∧ Plate r m 0 ∧
    D.A=D.clip j ∪ D.wing j i t ∪ D.wing j r u

theorem three_of {J I R z v y : ℕ} (h : Exhibits D.A (sheet w))
    (p : FanRow (sheet w) J I R (z,2,2,c,0) (v,1,0,l,0) (y,1,0,m,0))
    (s : z+2*c+(v+2*l)+(y+2*m)=84) : Three D c l m := by
  obtain ⟨j,i,r,t,u,x,b,ne,d,f,g⟩ := fan_rows h.1 (h.2.2 D rfl) p rfl
  obtain ⟨_,n,dd,_⟩ := (state_iff h.1).mp d
  obtain ⟨lt,ru⟩ := zeros h.1 x b ne n dd
  obtain ⟨j₁,j₂⟩ := read_plate h.1 d
  obtain ⟨i₁,i₂⟩ := read_plate h.1 f
  obtain ⟨r₁,r₂⟩ := read_plate h.1 g
  refine ⟨_,_,_,_,_,x,b,ne,lt,ru,j₁,i₁,r₁,D.join_whole (by decide) h.1 x b ne ?_⟩
  rw [j₂,i₂,r₂,s,formula]
  decide

theorem three1 (h : Exhibits D.A (sheet 1)) : Three D 4 6 12 :=
  three_of (J:=0) (I:=1) (R:=2) (z:=5) (v:=10) (y:=25) h
    (by unfold FanRow;decide +kernel) (by decide)

theorem three2 (h : Exhibits D.A (sheet 2)) : Three D 4 8 10 :=
  three_of (J:=0) (I:=1) (R:=2) (z:=5) (v:=15) (y:=20) h
    (by unfold FanRow;decide +kernel) (by decide)

theorem three3 (h : Exhibits D.A (sheet 3)) : Three D 6 10 6 :=
  three_of (J:=1) (I:=2) (R:=0) (z:=10) (v:=20) (y:=10) h
    (by unfold FanRow;decide +kernel) (by decide)

theorem three4 (h : Exhibits D.A (sheet 4)) : Three D 10 6 6 :=
  three_of (J:=2) (I:=0) (R:=1) (z:=20) (v:=10) (y:=10) h
    (by unfold FanRow;decide +kernel) (by decide)

theorem three5 (h : Exhibits D.A (sheet 5)) : Three D 8 8 6 :=
  three_of (J:=1) (I:=2) (R:=0) (z:=15) (v:=15) (y:=10) h
    (by unfold FanRow;decide +kernel) (by decide)

theorem three6 (h : Exhibits D.A (sheet 6)) : Three D 6 8 8 :=
  three_of (J:=0) (I:=1) (R:=2) (z:=10) (v:=15) (y:=15) h
    (by unfold FanRow;decide +kernel) (by decide)

end Hex.Honey.Books
