import ShoreSix
import NinthDesk
import GridRun10

/-! Use the terminal-pair exclusion rules at order ten for an arbitrary permitted local target. The two lists may be different. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

open Grow Charge Frontier
variable {S T W Z : Stock} {H : List Pt} {m n : ℕ} {R : Matrix m} {L : List Tag}
  {P : List (Fin m × Bool)} {U : List (Seat × Seat)} {G : List Pose}
  {f : V → Fin m} {pick : Fin m → Seat} {rev : Bool}

def Venue (S T Z : Stock) (n : ℕ) (A : List Pt) : Prop :=
  ∀ (D : World) ⦃j : D.Area⦄ ⦃t u : D.Gate⦄,
    Optimal D.A 10 → D.Rates j t u n 2 → D.TwoSides j t u S T →
    Congruent A.toFinset (D.clip j) → Within Z D.A

theorem venue_works (same : rev=true → S=T) (id : Identified H R f)
    (check : Pruned R 0 L P)
    (loc : ∀ w ∈ P, SeatsAt H f [w] [pick w.1]) (screen : PairDesk H rev n 2 L P pick U G)
    (use : ∀ p ∈ U, JoinsAt Z H p.1 p.2 S T) : Venue S T Z n H := by
  intro E j t u a d s e
  obtain ⟨_,_,h⟩ := e
  exact E.pair_at (by decide) a d s same id check loc screen use h

theorem Venue.mono (a : Venue S T W n H) (m : ∀ C ∈ W, C ∈ Z) : Venue S T Z n H := by
  intro E j t u q h v e
  obtain ⟨B,b,r⟩ := a E q h v e
  exact ⟨B,m B b,r⟩

theorem from_six (a : Optimal D.A 10) (x : D.JoinAt j i t) (b : Plate i 6 0) :
    D.FaceSide j t add6 (D.wing j i t) :=
  D.leaf_side (D.trim_optimal (by decide) a t) x
    (six_leaf D (by decide) a x.own b.1) add6_checked

theorem four_in (h : Exhibits D.A (sheet 4)) (p : OnStock (Venue add6 add6 Z 4) grid10) :
    Within Z D.A := by
  obtain ⟨j,i,r,t,u,x,y,ne,l,w,⟨q,d,e⟩,b,c,m⟩ := three4 h
  have hk : 3≤10 := by decide
  have f := D.region_list hk h.1.2.2.1 h.1.2.2.2 j
  unfold Region.listed at f
  have g := D.optimal_compact hk h.1 j
  have z : (D.sector j).core.card=10 :=
    ((D.sector j).bare_card g).trans (show (D.figures j).z=10 by omega)
  obtain ⟨A,v,a⟩ := D.matched_rim g z q d level10 gridRun10
  unfold gap at e
  have o : D.Rates j t u 4 2 := ⟨by omega,x.joint,y.joint,ne,fun _ => l,fun _ => w⟩
  exact p _ v D h.1 o (D.twin_leaves x y ne m (from_six h.1 x b) (from_six h.1 y c)) a

theorem covers_four (p : OnStock (Venue add6 add6 Z 4) grid10) :
    ∀ A, Exhibits A (sheet 4) → Within Z A := by
  intro A h
  obtain ⟨M,b⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,b⟩
  exact four_in (D:=D) h p

end Hex.Honey.Books
