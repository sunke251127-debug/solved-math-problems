import PairedFloor

/-! Read a list of open terminals directly from a verified center table. -/
namespace Hex.Honey.QuotientData
open Finset Frontier Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {h n m d k z : ℕ} {A S X Y Z : Finset Pt} {L : List Pt}
  {R : Matrix m} {hop : Fin m → Fin m → Fin d} {i j r : Fin m}
  {T : QuotientData h n m d} {f : State} {g : Fin m → Bool}

structure PortSheet (T : QuotientData h n m d) (L : List Pt) (z : ℕ)
    (U : List Opening) (bill : (Fin m → Bool) → ℕ) : Prop where
  ready : ∀ p ∈ U, PortReady L.toFinset T.patch p
  live : ∀ v ∈ rimOf U, Live T.inside v
  cut : ∀ v ∈ rimOf U, T.block v ∉ decode m z
  eval : ∀ f (g : Fin m → Bool), (∀ v, Live T.inside v → f v=g (T.block v)) →
    tolls f U=bill g

variable {U : List Opening} {bill : (Fin m → Bool) → ℕ}

theorem PortSheet.nil : PortSheet T L z [] (fun _ => 0) :=
  ⟨by simp,by simp [rimOf],by simp [rimOf],fun _ _ _ => rfl⟩

theorem CenterTable.enter (e : T.CenterTable L R hop)
    (a : T.Socket X i) (b : Bool) (u : X ⊆ L.toFinset) (s : simple R i (!b))
    (w : i ∉ decode m z) (p : PortSheet T L z U bill) :
    PortSheet T L z ((X,b)::U) (fun g => lost (g i) b+bill g) := by
  constructor
  · intro q m
    rcases List.mem_cons.mp m with rfl|v
    · refine ⟨a.flat,u,T.socket_held e.good a,?_⟩
      simpa only [Bool.not_not] using T.socket_allows e.good e.law e.paths a s
    exact p.ready _ v
  · intro v m
    rw [rimOf] at m
    exact (mem_union.mp m).elim (a.sub _) (p.live _)
  · intro v m
    rw [rimOf] at m
    rcases mem_union.mp m with y|y
    · rw [(a.mark _ (a.sub _ y)).mp y]
      exact w
    exact p.cut _ y
  intro f g y
  rw [tolls,p.eval f g y]
  exact congrArg (· + bill g) (a.bill e.good b y)

theorem CenterTable.settle (e : T.CenterTable L R hop)
    (sheet : PortSheet T L z U bill) (price : MixedFloors R z (fun g => k-bill g))
    (sep : U.Pairwise fun p q => Apart p.1 q.1) {count : ℕ} (w : L.toFinset.card=count) :
    MultiCredit L.toFinset U k count := by
  refine ⟨e.flat,w,sep,T.patch,T.toLayout.exact_cells e.layout,
    T.toMesh.physical e.good.valid,sheet.ready,?_⟩
  apply e.mixed (target:=fun f => k-tolls f U) sheet.live sheet.cut price
  exact fun f g y => congrArg (k - ·) (sheet.eval f g y)

end Hex.Honey.QuotientData
