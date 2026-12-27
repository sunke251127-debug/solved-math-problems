import Chart

/-! Affine rotations and reflections in the coordinates of the honeycomb. -/
namespace Hex.Honey
namespace Chart
variable {c e : Bool} (F : Chart c) (G : Chart e)

def comp : Chart (xor c e) where
  f := F.f ∘ G.f
  inj := F.inj.comp G.inj
  d := F.d ∘ G.d
  a := F.a ∘ G.a
  reach i := by
    obtain ⟨j,rfl⟩ := F.reach i
    obtain ⟨k,rfl⟩ := G.reach j
    exact ⟨k,rfl⟩
  corners i := by
    obtain ⟨j,rfl⟩ := F.corners i
    obtain ⟨k,rfl⟩ := G.corners j
    exact ⟨k,rfl⟩
  move p i := by simp only [Function.comp_apply,F.move,G.move]
  angle i := by
    simp only [Function.comp_apply]
    have k := F.angle (G.a i)
    rcases G.angle i with ⟨a,b⟩|⟨a,b⟩
    · rwa [a,b]
    rw [a,b]
    exact k.elim (fun h => .inr h.symm) (fun h => .inl h.symm)
  shade i := by
    simp only [Function.comp_apply,F.shade,G.shade]
    cases c <;> cases e <;> cases tint i <;> rfl

theorem reflect {p q : Pt} (a : Adj (F.f p) (F.f q)) : Adj p q := by
  obtain ⟨i,h⟩ := F.back a
  exact ⟨i,(F.inj h).symm⟩

end Chart
structure Pose where
  center : Pt
  turn : I
  mirror : Bool
  deriving DecidableEq

namespace Pose
def map (g : Pose) (x : Pt) : Pt :=
  g.center+Chart.rot g.turn (if g.mirror then (x.2,x.1) else x)
def chart (g : Pose) : Chart (!tint g.turn) :=
  let f := Chart.base (c:= !tint g.turn) g.center g.turn (by simp)
  if g.mirror then f.swap else f
theorem action (g : Pose) (x : Pt) : g.chart.f x=g.map x := by
  unfold chart map
  cases g.mirror <;> rfl
theorem injective (g : Pose) : Function.Injective g.map := by
  intro p q h
  rw [← g.action,← g.action] at h
  exact g.chart.inj h
end Pose
end Hex.Honey
