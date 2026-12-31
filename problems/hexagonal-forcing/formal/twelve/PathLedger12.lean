import PathSeries12
import OffsetCover

/-! Collect ordered seat pairs for each of the three possible centres and preserve disjointness between columns. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Grow
namespace Saddle
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}

variable {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {k n : ℕ} {Z : Stock}

variable {W F C G H : Finset Pt} {a e : Seat × Seat} {P : List Pose}
  {I J' : List (Seat × Seat)} {V₁ V₂ : Stock}


structure PathPage where
  center : List Pt
  sites : List Seat
  series : PathSeries

structure PageProof (V₁ V₂ : Stock) (p : PathPage) : Prop where
  best : p.center ∈ bests3
  valid : StrictSeries p.series
  center : ∀ b, ∀ E ∈ p.series.stock b, PathAnchor E.toFinset p.center.toFinset
  covers : ∀ b, PathSeats p.center p.sites (listArm V₁ V₂ b) (p.series.stock b)

variable {W₀ : List Seat} {l : List Track} {d : Bool → ℕ}

def joinTrack (D : List Pt) (W₀ : List Seat) (l : List Track) (d : Bool → ℕ) : PathPage :=
  ⟨D,W₀,PathSeries.sum Track.series l d⟩

theorem joinTrack_ok (h : D ∈ bests3) (t : AllTurns D P)
    (c : ∀ x ∈ l, GoodTrack D V₁ V₂ x)
    (v : l.map Track.seats=I) (w : I.Pairwise (PathSplit P)) (r : PortOrder D W₀ I P)
    (n : ∀ b, (l.map (fun x => x.series.amount b)).sum=d b) :
    PageProof V₁ V₂ (joinTrack D W₀ l d) := by
  subst I
  refine ⟨h,series_sum (List.pairwise_map.mp w) (fun _ i => (c _ i).strict) ?_ n,?_,?_⟩
  · intro x y i j z b f E m J q
    exact ((c x i).mark b _ m).apart ((c y j).mark f _ q) t z
  · intro b E m
    obtain ⟨x,i,a⟩ := List.mem_flatMap.mp m
    exact ((c _ i).mark b E a).anchor
  intro b
  apply r.use
  intro a m
  obtain ⟨x,i,rfl⟩ := List.mem_map.mp m
  exact ((c _ i).covers b).mono fun _ j => List.mem_flatMap.mpr ⟨_,i,j⟩

variable {r₀ r₁ : PathPage} {pages : List PathPage}

theorem PageProof.rigid (u : PageProof V₁ V₂ r₀) (v : PageProof V₁ V₂ r₁)
    {b c : Bool} (i : E ∈ r₀.series.stock b) (j : J ∈ r₁.series.stock c)
    (m : Congruent E.toFinset J.toFinset) : r₀.center=r₁.center := by
  obtain ⟨a,F,t⟩ := m
  exact best3_fixed u.best v.best ⟨a,F,(u.center b E i).move (v.center c J j) t⟩

theorem PageProof.extend (u : PageProof V₁ V₂ r₀) (i : r₀ ∈ pages) (b : Bool) :
    PathSeats r₀.center r₀.sites (listArm V₁ V₂ b)
      (pages.flatMap (fun x => x.series.stock b)) :=
  (u.covers b).raise fun _ j => List.mem_flatMap.mpr ⟨_,i,j⟩

theorem joinPages (u : ∀ p ∈ pages, PageProof V₁ V₂ p)
    (v : (pages.map PathPage.center).Nodup)
    (n : ∀ b, (pages.map (fun p => p.series.amount b)).sum=d b) :
    StrictSeries (PathSeries.sum PathPage.series pages d) := by
  refine series_sum (List.pairwise_map.mp v) (fun _ i => (u _ i).valid) ?_ n
  exact fun _ _ i j f _ _ _ m _ q e => f ((u _ i).rigid (u _ j) m q e)

end Saddle
end Grow
end Hex.Honey
