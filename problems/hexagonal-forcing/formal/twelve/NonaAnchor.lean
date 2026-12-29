import NonaSplice

/-! Local, constant-size recognition of a terminal and of a branch
that can be attached to it with its full pin cost. -/
namespace Hex.Honey
open Finset Frontier Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {h n m d k : ℕ} {L Z X : List Pt} {T : QuotientData h n m d}
  {R : Matrix m} {hop : Fin m → Fin m → Fin d} {i j : Fin m}

namespace QuotientData

theorem CenterTable.pivot (z : T.CenterTable L R hop)
    (p : ∀ u ∈ Z, u ∈ L)
    (w : ∀ u ∈ L, ∀ d : I, Hits Z (corner u d) ↔ T.block (corner u d)=i)
    (o : simple R i false) (b : j≠i) : SupportedPivot L.toFinset Z.toFinset true 1 := by
  have e := T.toLayout.exact_cells z.layout
  have a : Z.toFinset ⊆ L.toFinset := fun _ r => List.mem_toFinset.mpr (p _ (List.mem_toFinset.mp r))
  have l : ∀ v ∈ verts Z.toFinset, Live T.inside v := by
    intro v h
    rw [e,← live_repr]
    exact verts_mono a h
  have mark (v) (h : Live T.inside v) : v ∈ verts Z.toFinset ↔ T.block v=i := by
    rw [e,← live_repr] at h
    obtain ⟨u,y,x⟩ := mem_verts.mp h
    obtain ⟨d,rfl⟩ := mem_corners.mp x
    rw [← hits_iff]
    exact w _ (List.mem_toFinset.mp y) d
  refine ⟨z.flat,a,T.patch,e,pivot_start (T.toMesh.physical z.good.valid) l ?_ ?_ ?_⟩
  · intro f h v p u q
    obtain ⟨g,_,r⟩ := T.read z.good f h
    rw [r v (l v p),r u (l u q),(mark v (l v p)).mp p,(mark u (l u q)).mp q]
  · intro f h g h' r'
    obtain ⟨r,v,t⟩ := T.read z.good f h
    have u := Frontier.relax z.law o ((T.links.same_states R hop z.paths r).mp v)
    apply (T.write z.good ((T.links.same_states R hop z.paths _).mpr u)).eqOn
      (T.toMesh.physical z.good.valid)
    intro x q
    change g x=if T.block x=i then true else r (T.block x)
    by_cases y : x ∈ verts Z.toFinset
    · rw [if_pos ((mark x q).mp y),r' x y]
    rw [if_neg (mt (mark x q).mpr y),h' x q y,t x q]
  obtain ⟨h,p⟩ := T.rep z.good j
  exact ⟨_,h,fun t => b (p.symm.trans ((mark _ h).mp t))⟩

theorem CenterTable.arm (z : T.CenterTable L R hop)
    (p : ∀ u ∈ basePair, u ∈ L)
    (w : ∀ u ∈ L, ∀ d : I, Hits basePair (corner u d) ↔ T.block (corner u d)=i)
    (o : simple R i false) (U : List (Row m))
    (v : Floor R (fullMask m) (neither i i) k U=true)
    (e : L.toFinset=basePair.toFinset ∪ X.toFinset)
    (a : Disjoint basePair.toFinset X.toFinset) : LockedArm basePair.toFinset X.toFinset true k := by
  let s : Seat := ((0,0),0)
  have r : Seat.cap s=basePair := by decide +kernel
  have h : ∀ u ∈ Seat.cap s, u ∈ L := r.symm ▸ p
  have y : T.Socket (Seat.cap s).toFinset i :=
    T.socket_at z.layout (by decide +kernel) h (by rw [r];exact w)
  have u := z.base_cost y (show simple R i (!tint s.2) from o) U v h
  rw [r,e] at u
  exact ⟨u,a⟩

end QuotientData
open Grow
variable {k : ℕ} {X : List Pt}
theorem LockedArm.turn (s : Seat) (h : LockedArm basePair.toFinset X.toFinset true k) :
    LockedArm (Seat.cap s).toFinset (turned s X).toFinset (tint s.2) k := by
  have u := h.map s.pose.chart
  rw [funext s.pose.action,← map_list,← map_list] at u
  have e : basePair.map s.pose.map=Seat.cap s := by
    simp [basePair,Seat.cap,Seat.first_ray,Seat.second_ray]
  rw [e] at u
  have g : recolour (!tint s.pose.turn) true=tint s.2 := by
    simp [recolour,Seat.pose]
  rw [g] at u
  exact u

end Hex.Honey
