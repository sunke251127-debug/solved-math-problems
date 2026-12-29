import OneMirror
import PairParity

/-! A colour-preserving reflection pairs every source outside a region that it fixes. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Wheel
variable {D} (p : D.Wheel)

theorem start_image (c : (!tint p.g.turn)=false) (m : t.val ∈ D.starts true) :
    (p.gateMap t).val ∈ D.starts true := by
  let g := placement (D:=D) (E:=D) p.keep
  have h := mem_minima.mp m
  apply mem_minima.mpr
  intro x r
  have e : D.le (g.symm x) (g.symm (g t.val)) := by
    have y := place_order (place_inverse (D:=D) (E:=D) p.keep) r
    rwa [if_neg (by rw [c];decide)] at y
  rw [Equiv.symm_apply_apply] at e
  show x=g t.val
  rw [← h _ e,Equiv.apply_symm_apply]

theorem outside_even (hk : 3≤k) (a : Optimal D.A k) (v : p.g.mirror=true)
    (c : (!tint p.g.turn)=false) (m : p.areaMap i=i) :
    2 ∣ k-(D.ports true i).card := by
  have z := D.actual_tight (show 3≤forcing D.A by rw [a.2.2.1];exact hk)
    (by rw [a.2.2.1];exact a.2.2.2)
  rw [a.2.2.1] at z
  let X := univ.filter (fun t : D.Gate => t.val ∈ D.starts true ∧ t ∉ D.split.neighbors i)
  have e : X.image Subtype.val=D.starts true \ D.ports true i := by
    ext b
    rw [mem_image,mem_sdiff]
    constructor
    · rintro ⟨t,n,rfl⟩
      have w := (mem_filter.mp n).2
      exact ⟨w.1,fun d => w.2 ((D.near i t).mp (D.atPort.mp d).1)⟩
    rintro ⟨u,w⟩
    let t : D.Gate := ⟨b,D.inTops.mpr (D.in_gate u)⟩
    exact ⟨t,mem_filter.mpr ⟨mem_univ _,u,fun l => w (D.atPort.mpr ⟨(D.near i t).mpr l,u⟩)⟩,rfl⟩
  rw [← z.1,← card_sdiff_of_subset (D.port_sub true i),← e,
    card_image_of_injective _ Subtype.val_injective]
  apply paired_card p.gate_action
  · intro t d
    have w := (mem_filter.mp d).2
    refine mem_filter.mpr ⟨mem_univ _,p.start_image c w.1,?_⟩
    intro l
    have r := p.port l
    rw [p.gate_action t,m] at r
    exact w.2 r
  intro t d u
  obtain ⟨j,n,y,_⟩ := p.parent_area m u
  have r := p.one_region hk a v m y
  subst j
  exact (mem_filter.mp d).2.2 n

end Wheel

end Hex.Honey.World
