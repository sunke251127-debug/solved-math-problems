import DockFixed
import TrineLayout
import TrineSteps

/-! A reflection cannot fix two different regions incident to one terminal. Covers the 4-cell and 6-cell cases. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Wheel
variable {D} (p : D.Wheel)

theorem fixed_three (X : Finset D.Area) (h : X.card=3)
    (g : ∀ s ∈ X, p.areaMap s ∈ X) (x : i ∈ X) (y : j ∈ X) (n : j≠i)
    (v : p.areaMap i=i) (w : p.areaMap j=j) :
    ∀ s ∈ X, p.areaMap s=s := by
  have k : j ∈ X.erase i := mem_erase.mpr ⟨n,y⟩
  have a : ((X.erase i).erase j).card≤1 := by
    rw [card_erase_of_mem k,card_erase_of_mem x,h]
  intro s l
  by_cases e : s=i
  · rwa [e]
  by_cases f : s=j
  · rwa [f]
  have ne : p.areaMap s≠i := fun z => e (p.area_action.injective (z.trans v.symm))
  have nf : p.areaMap s≠j := fun z => f (p.area_action.injective (z.trans w.symm))
  exact card_le_one.mp a _ (mem_erase.mpr ⟨nf,mem_erase.mpr ⟨ne,g _ l⟩⟩)
    s (mem_erase.mpr ⟨f,mem_erase.mpr ⟨e,l⟩⟩)

theorem no_double (h : D.Trim t) (z : p.g.mirror=true) (u : p.gateMap t=t)
    (v : p.areaMap i=i) (w : p.areaMap j=j) (n : j≠i)
    (a : t ∈ D.split.neighbors i) (b : t ∈ D.split.neighbors j)
    (d : D.numRegion t=2) : False := by
  obtain ⟨F,f⟩ := D.dock_exists (h.small i) a
  obtain ⟨R,m,_,G,o,e⟩ := D.shared_layout h d n b f
  have g := p.diagonal h f v u z w o e
  have c : ∀ R ∈ bridges, R.side.1.1≠R.side.1.2 := by decide +kernel
  exact c _ m g

theorem no_triple (h : D.Trim t) (z : p.g.mirror=true) (u : p.gateMap t=t)
    (hk : 3≤k) (a : Optimal D.A k) (d : D.numRegion t=3)
    (fix : ∀ s ∈ D.adjacentAreas t, p.areaMap s=s) : False := by
  obtain ⟨r,y,m⟩ := D.ternary_root hk a ((D.at_fork 3).mpr d)
  have b := (D.at_joint.mp m).1
  have l := D.at_area.mpr b
  have count : 1<((D.adjacentAreas t).erase r).card := by
    rw [card_erase_of_mem l,D.area_card,d]
    decide
  obtain ⟨i,o,j,q,n⟩ := one_lt_card.mp count
  obtain ⟨ni,xi⟩ := mem_erase.mp o
  obtain ⟨nj,xj⟩ := mem_erase.mp q
  have e (s) (c : s≠r) : (D.figures s).D=0 :=
    Nat.eq_zero_of_not_pos (fun v => c (D.positive_unique hk a y v))
  obtain ⟨F,f⟩ := D.dock_exists (h.small _) b
  obtain ⟨R,k,_,⟨G,g,tg⟩,H,c,tc⟩ := D.tripod_layout germSteps h d f ni nj n
    (D.at_area.mp xi) (D.at_area.mp xj) (e i ni) (e j nj)
  have x := p.diagonal h f (fix _ l) u z (fix _ xi) g tg
  have y := p.diagonal h f (fix _ l) u z (fix _ xj) c tc
  have test : ∀ R ∈ tripods, R.west.1.1≠R.west.1.2 ∨ R.east.1.1≠R.east.1.2 :=
    by decide +kernel
  exact (test _ k).elim (fun t => t x) (fun t => t y)

theorem fixed_incident (hk : 3≤k) (a : Optimal D.A k)
    (z : p.g.mirror=true) (u : p.gateMap t=t)
    (v : p.areaMap i=i) (w : p.areaMap j=j)
    (x : t ∈ D.split.neighbors i) (y : t ∈ D.split.neighbors j) : j=i := by
  by_contra n
  have f := D.at_area.mpr x
  have g := D.at_area.mpr y
  have c : 1<(D.adjacentAreas t).card := one_lt_card.mpr ⟨j,g,i,f,n⟩
  have d := (D.six_cells hk a.2.2.1 a.2.2.2 t).1
  have h := D.trim_optimal hk a t
  rw [D.area_card] at c
  by_cases r : D.numRegion t=2
  · exact p.no_double h z u v w n x y r
  have k : D.numRegion t=3 := by omega
  refine p.no_triple h z u hk a k
    (p.fixed_three _ ((D.area_card t).trans k) ?_ f g n v w)
  intro s m
  have a := p.port (D.at_area.mp m)
  rw [u] at a
  exact D.at_area.mpr a

end Wheel

end Hex.Honey.World
