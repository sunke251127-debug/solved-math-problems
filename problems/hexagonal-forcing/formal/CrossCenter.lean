import CaseCover
import SpanDivision

/-! Locate joint optima in the area-minimizing catalogue.
We use the same two marked ports twice, once for each catalogue. -/
namespace Hex.Honey
open Finset Grow Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {A : Finset Pt} {S T : Stock} {r y : CenterCase}

def Grow.CentralSpan (r : CenterCase) (S : Stock) (p : Seat × Seat) :=
  r.base=best3_0 ∧ r.west=p.1 ∧ r.east=p.2 ∧ JoinsAt S best3_0 p.1 p.2 addL3 addL3

namespace World
variable (D : World) {j : D.Area} {t u : D.Gate} {c : Bool} {F : Chart c}
variable {s f : Seat} {z : Pose} {p : Seat × Seat}

theorem span_middle (a : Optimal D.A 11) (v : D.LeafFee j 0)
    (x : D.Leg j t 0) (b : D.Leg j u 0) (n : D.hue t.val ≠ D.hue u.val) :
    D.MiddleNode j := by
  obtain ⟨_,i,m⟩ := D.eleven_center a
  by_cases e : j=i
  · exact e.symm ▸ m
  obtain ⟨h,d⟩ := card_eq_one.mp (m.2.2 _ v.away e)
  have eq (w) (l : w ∈ D.joint j) : w=h := mem_singleton.mp (d ▸ l)
  exact (n (congrArg (fun q : D.Gate => D.hue q.val) ((eq t x.link).trans (eq u b.link).symm))).elim

theorem central_group (a : Optimal D.A 11) (v : D.LeafFee j 0)
    (w : D.Binary) (x : D.Leg j t 0) (b : D.Leg j u 0) (n : D.hue t.val ≠ D.hue u.val)
    (E : D.clip j=best3_0.toFinset.image F.f) (h : D.Display j t F s) (l : D.Display j u F f)
    (ds : markFit p.1 s z=true) (df : markFit p.2 f z=true) (eq : aligned best3_0 best3_0 z=true)
    (g : CentralSpan r S p) : Within S D.A ∧ D.Recognizes r := by
  have im : D.clip j=best3_0.toFinset.image (F.comp z.chart).f := by
    change D.clip j=best3_0.toFinset.image (F.f ∘ z.chart.f)
    have y := same_iff.mp eq
    rw [map_list] at y
    rw [E,← image_image,funext z.action,y]
  have u₁ := D.show_move h ds
  have u₂ := D.show_move l df
  refine ⟨D.legs_fit (by decide) a rfl (by decide) w x b v n short_leg short_leg im u₁ u₂ g.2.2.2,
    j,D.span_middle a v x b n,t,x.link,u,b.link,fun e => n (congrArg (fun q : D.Gate => D.hue q.val) e),_,F.comp z.chart,?_,?_,?_⟩
  · rw [g.1]
    exact im
  · rw [g.2.1]
    exact u₁
  rw [g.2.2.1]
  exact u₂

theorem recover_span (a : Optimal D.A 11) (q : ∀ i, D.PathSite i)
    (h : D.Reading 2 [0,0,0])
    (g : ∀ p ∈ longSeats3x0, CentralSpan r S p ∨ CentralSpan y T p) :
    Within S D.A ∧ D.Recognizes r ∨ Within T D.A ∧ D.Recognizes y := by
  have hk : 3≤11 := by decide
  have w := (D.path_kinds hk a q).binary
  obtain ⟨j,t,u,o,⟨x⟩,⟨b⟩,n⟩ := D.span_path (by decide) a q h
  have v := (D.standard_away hk a o.fee_eq).resolve_left (fun l => o.away l.1)
  obtain ⟨_,F,E⟩ := (D.six_cells_iff hk a v).mp (by simpa using (D.leaf_rates hk a o).2.2.2)
  have m := D.read_displays Fixed3A.identified Menu3A.checked Fixed3A.placed hk a
    (D.target_three v).ge E.symm
  obtain ⟨s,h₀,h₁⟩ := m _ x.link
  obtain ⟨f,h₂,h₃⟩ := m _ b.link
  have ne := D.shown_opposite (D.optimal_compact hk a j) h₁ h₃ n
  obtain ⟨p,k,z,_,ds,df,eq⟩ := pairs3x0 _ h₀ _ h₂ ne
  exact (g p k).imp (D.central_group a o w x b n E h₁ h₃ ds df eq)
    (D.central_group a o w x b n E h₁ h₃ ds df eq)

end World
end Hex.Honey
