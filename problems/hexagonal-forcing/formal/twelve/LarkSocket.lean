import LarkExtend
import TrineCells

/-! Read a four-cell outer room and a two-cell leaf contact in a 15-cell patch. Only the two designated terminal blocks must be kept fixed. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace QuotientData
open Frontier Grow
variable {h n m d k : ℕ} {L X : List Pt} {t : Seat} {T : QuotientData h n m d}
  {R : Matrix m} {hop : Fin m → Fin m → Fin d} {i j : Fin m}

theorem CenterTable.outer (a : T.CenterTable L R hop) (h₀ : X.toFinset.Nonempty)
    (h₁ : linkedList X=true) (h₂ : chi X.toFinset=1) (sub : ∀ p ∈ X, p ∈ L)
    (z : ∀ p ∈ L, ∀ d : I, Hits X (corner p d) ↔ T.block (corner p d)=i) :
    T.Socket X.toFinset i := by
  have ls := a.layout
  have e := T.toLayout.exact_cells ls
  refine ⟨(flat_iff h₀ (linked_meets h₁)).mpr h₂,?_,?_⟩
  · intro v a
    rw [e,← live_repr]
    exact verts_mono (fun _ h => List.mem_toFinset.mpr (sub _ (List.mem_toFinset.mp h))) a
  intro v h
  rw [e,← live_repr] at h
  obtain ⟨p,w,x⟩ := mem_verts.mp h
  obtain ⟨a,rfl⟩ := mem_corners.mp x
  rw [← hits_iff]
  exact z _ (List.mem_toFinset.mp w) a

theorem CenterTable.couple (z : T.CenterTable L R hop)
    (p : T.Socket X.toFinset i) (q : T.Socket (Seat.cap t).toFinset j)
    (a : simple R i false) (b : simple R j (!tint t.2))
    (f : ∀ x ∈ Seat.cap t, ∀ y ∈ X, ¬(x=y ∨ Adj x y))
    (U : List (Row m)) (v : Floor R (fullMask m) (neither j i) k U=true)
    (ls : ∀ x ∈ X, x ∈ L) (rs : ∀ x ∈ Seat.cap t, x ∈ L) :
    Lark.Coupler L.toFinset X.toFinset (Seat.cap t).toFinset (tint t.2) k := by
  refine ⟨z.flat,q.flat,fun _ h => List.mem_toFinset.mpr (ls _ (List.mem_toFinset.mp h)),
    fun _ h => List.mem_toFinset.mpr (rs _ (List.mem_toFinset.mp h)),apart_check f,
    _,T.toLayout.exact_cells z.layout,T.toMesh.physical z.good.valid,
    T.socket_held z.good q,?_,T.socket_allows z.good z.law z.paths p a,?_,
    T.fixed_two z.good z.law z.paths q p v⟩
  · intro f h x hx y hy
    obtain ⟨g,_,t⟩ := T.read z.good f h
    rw [t x (p.sub _ hx),t y (p.sub _ hy),(p.mark x (p.sub _ hx)).mp hx,(p.mark y (p.sub _ hy)).mp hy]
  simpa only [Bool.not_not] using T.socket_allows z.good z.law z.paths q b

end QuotientData
end Hex.Honey
