import Order6A
import Order6B
import Order6C
import Order6D
import Order6E
import TwinMarks

/-! The small region distinguishes the ordered direction in the middle.
Classify it without allowing an exchange of the two ends. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
variable (D : World) {k n p q : ℕ} {i j r : D.Area} {t u : D.Gate}
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

open Charge Frontier

theorem directed_six (a : Optimal D.A 6)
    (v : t ∈ D.zeroPorts j) (z : u ∈ D.zeroPorts j) (ne : t≠u)
    (x : D.JoinAt j i t) (y : D.JoinAt j r u)
    (q : (D.figures j).q=6) (b : (D.figures i).q=2) (d : (D.figures r).q=6)
    {m : ℕ} {A : List Pt} {Z : Stock} {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}
    {B : List (Seat × Seat)} {G : List Pose} {f : V → Fin m} {pick : Fin m → Seat}
    (e : Congruent A.toFinset (D.clip j)) (id : Identified A R f) (check : Verified A R 0 L P)
    (loc : ∀ w ∈ P, SeatsAt A f [w] [pick w.1]) (screen : DirectedScreen A L P pick B G)
    (use : ∀ p ∈ B, JoinsAt Z A p.1 p.2 add2 add6) : Within Z D.A := by
  have hk : 3≤6 := by decide
  have g := (D.small_gap hk a x.sep (.inl b)).1
  have w := D.join_whole hk a x y ne (by
    rw [(D.clip_counts hk a j).2.2.2 q,(D.clip_counts hk a i).1 b,
      (D.clip_counts hk a r).2.2.2 d,formula]
    decide)
  obtain ⟨_,F,l⟩ := e
  exact D.ordered_middle hk a (by unfold gap at g;omega) v z ne x y b d w l id check loc screen use

def ShortOriented (j i r : D.Area) (t u : D.Gate) :=
  t ∈ D.zeroPorts j ∧ u ∈ D.zeroPorts j ∧ t≠u ∧ D.JoinAt j i t ∧ D.JoinAt j r u ∧
    (D.figures i).q=2 ∧ (D.figures r).q=6 ∧ (D.figures j).q=6

def SixMiddle (B : List Pt) : Prop :=
  ∃ j i r t u, D.ShortOriented j i r t u ∧ Congruent B.toFinset (D.clip j)

def TwoMiddle : Prop :=
  ∃ (j i r : D.Area) (t u : D.Gate), t≠u ∧ D.JoinAt j i t ∧ D.JoinAt j r u ∧
    (D.figures j).q=2 ∧ (D.figures i).q=6 ∧ (D.figures r).q=6

theorem short_kind (a : Optimal D.A 6) (s : D.ShortOrder) :
    D.TwoMiddle ∨ D.SixMiddle best3_0 ∨ D.SixMiddle best3_1 ∨ D.SixMiddle best3_2 ∨
    D.SixMiddle best3_3 ∨ D.SixMiddle other3_0 := by
  obtain ⟨j,i,r,t,u,v,z,ne,x,y,d,p⟩ := D.short_fork a s
  rcases p with ⟨q,b⟩|⟨q,b⟩
  · exact Or.inl ⟨_,_,_,_,_,ne,x,y,q,b,d⟩
  have h := D.region_list (by decide) a.2.2.1 a.2.2.2 j
  unfold Region.listed at h
  obtain ⟨L,w,e⟩ := match_six (D.optimal_compact (by decide) a j) q (by omega)
  have o : D.SixMiddle L := ⟨_,_,_,_,_,⟨v,z,ne,x,y,b,d,q⟩,e⟩
  simp only [Grow.matchList,bests3,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false,or_assoc] at w
  rcases w with rfl|rfl|rfl|rfl|rfl
  · exact .inr (.inl o)
  · exact .inr (.inr (.inl o))
  · exact .inr (.inr (.inr (.inl o)))
  · exact .inr (.inr (.inr (.inr (.inl o))))
  exact .inr (.inr (.inr (.inr (.inr o))))

end Hex.Honey.World
