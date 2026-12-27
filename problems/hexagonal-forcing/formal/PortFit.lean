import ClipMatch
import PrescribedRoot

/-! A rigid placement is fixed by the image of the origin and its
two first neighbours. Both possible orders of the two neighbours
are retained in an oriented catalogue. -/
namespace Hex.Honey
open Finset
namespace Chart
variable {c b : Bool} (F : Chart c) (G : Chart b)
theorem three (z : F.f 0=G.f 0) (a : F.f (1,0)=G.f (1,0)) (d : F.f (0,1)=G.f (0,1)) :
    F.f=G.f := by
  have step (i) (h : F.f (0+dir i)=G.f (0+dir i)) : F.d i=G.d i := by
    rw [← F.move,← G.move,z,add_right_inj] at h
    exact dir_inj h
  exact F.same_map G z (step 0 a) (step 1 d)
end Chart

namespace Seat
def cap (s : Seat) := [lo s,hi s]
theorem cap_set (s : Seat) : (Seat.cap s).toFinset={lo s,hi s} := by simp [cap]
def privateCount (L : List Seat) (s : Seat) (b : Bool) :=
  (L.toFinset.filter fun u => u ≠ s ∧ (!tint u.2)=b).card
end Seat

namespace Grow
open Seat
variable {T : Stock} {A Q : Finset Pt} {p : Pt} {B : List Pt} {U : List Seat} {s : Seat}

def Posed (T : Stock) (A : Finset Pt) (p : Pt) (Q : Finset Pt) : Prop :=
  ∀ (b) (G : Chart b), G.f 0=p → {G.f (1,0),G.f (0,1)}=Q →
    ∃ L ∈ T, A \ Q=L.toFinset.image G.f

theorem Posed.map (a : Posed T A p Q) {c} (F : Chart c) :
    Posed T (A.image F.f) (F.f p) (Q.image F.f) := by
  intro b G z v
  have x : (F.inverse.comp G).f 0=p := by change F.inverse.f (G.f 0)=_;rw [z,F.undo]
  have y : {(F.inverse.comp G).f (1,0),(F.inverse.comp G).f (0,1)}=Q := by
    have e := congrArg (Finset.image F.inverse.f) v
    rw [image_insert,image_singleton,F.unimage] at e
    exact e
  obtain ⟨L,m,u⟩ := a _ _ x y
  refine ⟨_,m,?_⟩
  rw [← image_sdiff _ _ F.inj,u,image_image]
  apply image_congr
  intro q _
  exact F.redo _

def option (s : Seat) (r : Bool) := if r then (hi s,lo s) else (lo s,hi s)
def fitsTest (A : List Pt) (s : Seat) (L : List Pt) (g : Pose) (r : Bool) : Bool :=
  decide (g.map 0=s.1 ∧ g.map (1,0)=(option s r).1 ∧ g.map (0,1)=(option s r).2) &&
    aligned L (A.filter fun p => decide (p ∉ Seat.cap s)) g

theorem fits_one {A L : List Pt} {j : ℕ} {r : Bool} {g : Pose}
    (m : T[j]?=some L) (w : fitsTest A s L g r=true)
    {c} (F : Chart c) (z : F.f 0=s.1) (a : F.f (1,0)=(option s r).1)
    (b : F.f (0,1)=(option s r).2) :
    ∃ L ∈ T, A.toFinset \ (Seat.cap s).toFinset=L.toFinset.image F.f := by
  obtain ⟨h,y⟩ := Bool.and_eq_true_iff.mp w
  obtain ⟨u,v,t⟩ := of_decide_eq_true h
  have e := F.three g.chart (by rw [g.action,z,u]) (by rw [g.action,a,v]) (by rw [g.action,b,t])
  refine ⟨_,List.mem_of_getElem? m,?_⟩
  have f : (A.filter fun p => decide (p ∉ Seat.cap s)).toFinset=A.toFinset \ (Seat.cap s).toFinset := by
    ext
    simp
  rw [e,funext g.action,← f,← same_iff.mp y,map_list]

theorem fits_two {A L K : List Pt} {i j : ℕ}
    (m : T[i]?=some L) (n : T[j]?=some K) (g q : Pose)
    (a : fitsTest A s L g false=true) (b : fitsTest A s K q true=true) :
    Posed T A.toFinset s.1 (Seat.cap s).toFinset := by
  intro c F z p
  rw [cap_set] at p
  have r : F.f (1,0)=lo s ∨ F.f (1,0)=hi s := by
    have w : F.f (1,0) ∈ ({lo s,hi s} : Finset Pt) := p ▸ mem_insert_self ..
    simpa using w
  have t : F.f (0,1)=lo s ∨ F.f (0,1)=hi s := by
    have w : F.f (0,1) ∈ ({lo s,hi s} : Finset Pt) := by rw [← p];simp
    simpa using w
  have ne := F.ne (show ((1,0) : Pt) ≠ (0,1) by decide)
  rcases r with x|x
  · exact fits_one m a F z x (t.resolve_left (fun v => ne (x.trans v.symm)))
  exact fits_one n b F z x (t.resolve_right (fun v => ne (x.trans v.symm)))

def Feasible (B : List Pt) (U : List Seat) (s : Seat) : Prop :=
  ∀ b r, Anchored (model B U).toFinset (verts (Seat.cap s).toFinset) b r → privateCount U s b ≤ r

def LeafTest (T : Stock) (B : List Pt) (U : List Seat) : Prop :=
  HasPerfect (model B U).toFinset →
    ∀ s ∈ U, Feasible B U s → Posed T (model B U).toFinset s.1 (Seat.cap s).toFinset

theorem bad_root {r : ℕ} {b} (a : Anchored (model B U).toFinset (verts (Seat.cap s).toFinset) b r)
    (d : r < privateCount U s b) (f : Feasible B U s) :
    Posed T (model B U).toFinset s.1 (Seat.cap s).toFinset :=
  (not_le.mpr d (f _ _ a)).elim

end Grow
end Hex.Honey
