import PairCost
import PanelFit
import ForkTree

/-! Recover the simultaneous placements of two zero-cost contacts
using one and the same coding of the central clip. -/
namespace Hex.Honey
open Finset Grow Charge Frontier
open scoped Classical
variable {h p m d k : ℕ} {A : List Pt} {Z W : Stock} {c : Bool} {F : Chart c}
variable {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}
variable {B : List (Seat × Seat)} {G : List Pose} {f : V → Fin m} {pick : Fin m → Seat}

theorem QuotientData.CenterTable.identify {T : QuotientData h p m d} {hop}
    (z : T.CenterTable A R hop) (b : 0<h) (e : T.Correct) :
    Identified A R T.block :=
  Charge.identify T hop b z.layout e z.good z.law z.paths

def PairPositions (A : List Pt) (s t : Seat) (B : List (Seat × Seat)) (G : List Pose) :=
  ∃ v ∈ B, ∃ g ∈ G, aligned A A g=true ∧
    ((markFit v.1 s g=true ∧ markFit v.2 t g=true) ∨
      (markFit v.1 t g=true ∧ markFit v.2 s g=true))

def PairScreen (A : List Pt) (L : List Tag) (P : List (Fin m × Bool))
    (pick : Fin m → Seat) (B : List (Seat × Seat)) (G : List Pose) :=
  ∀ x ∈ P, ∀ y ∈ P, PairPositions A (pick x.1) (pick y.1) B G ∨ ¬ FreePair 2 L x y

theorem JoinsAt.deadL {s t : Seat} (v : Accepts A s W []) : JoinsAt Z A s t W W := by
  intro X x b
  obtain ⟨_,n,_⟩ := v X x b
  contradiction

theorem JoinsAt.deadR {s t : Seat} (v : Accepts A t W []) : JoinsAt Z A s t W W := by
  intro _ _ _ Y y b
  obtain ⟨_,n,_⟩ := v Y y b
  contradiction

namespace World
variable (D : World) {i j r : D.Area} {t u : D.Gate}

theorem middle_in_frame (hk : 3 ≤ k) (a : Optimal D.A k) (h : (2:ℤ) ≤ D.target j)
    (v : t ∈ D.zeroPorts j) (z : u ∈ D.zeroPorts j) (ne : t ≠ u)
    (x : D.JoinAt j i t) (y : D.JoinAt j r u) (b : (D.figures i).q=6) (d : (D.figures r).q=6)
    (g : D.A=D.clip j ∪ D.wing j i t ∪ D.wing j r u)
    (e : D.clip j=A.toFinset.image F.f)
    (id : Identified A R f) (check : Verified A R 0 L P)
    (loc : ∀ w ∈ P, SeatsAt A f [w] [pick w.1]) (screen : PairScreen A L P pick B G)
    (use : ∀ p ∈ B, JoinsAt Z A p.1 p.2 add6 add6) : Within Z D.A := by
  obtain ⟨C,rfl⟩ := id
  have o := D.optimal_compact hk a j
  obtain ⟨K,l⟩ := D.placed_key o C F e.symm
  obtain ⟨m,n,q⟩ := check.toMenu.free_pair (n:=2) K hk a h v z ne
  obtain ⟨s,w,ht⟩ := D.display_from_blocks o e.symm (loc _ m) l (List.mem_singleton_self _) x.joint
  obtain ⟨r',p,hu⟩ := D.display_from_blocks o e.symm (loc _ n) l (List.mem_singleton_self _) y.joint
  rw [List.mem_singleton] at w p
  subst s r'
  obtain ⟨ab,mem,U,_,eq,alt⟩ := (screen _ m _ n).resolve_right (not_not.mpr q)
  have im : D.clip j=A.toFinset.image (F.comp U.chart).f := by
    change D.clip j=A.toFinset.image (F.f ∘ U.chart.f)
    have w := same_iff.mp eq
    rw [map_list] at w
    rw [e,← image_image,funext U.action,w]
  have lt := D.trim_optimal hk a t
  have lu := D.trim_optimal hk a u
  have bt := six_leaf D hk a x.own b
  have bu := six_leaf D hk a y.own d
  rcases alt with ⟨w,p⟩|⟨w,p⟩
  · exact D.fork_in_frame lt lu x y ne g bt bu add6_checked add6_checked im
      (D.show_move ht w) (D.show_move hu p) (use _ mem)
  rw [union_assoc,union_comm (D.wing j i t),← union_assoc] at g
  exact D.fork_in_frame lu lt y x ne.symm g bu bt add6_checked add6_checked im
    (D.show_move hu w) (D.show_move ht p) (use _ mem)

end World
end Hex.Honey
