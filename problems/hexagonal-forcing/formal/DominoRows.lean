import ClipMatch
import ChainStates

/-! Reading a matching on an arbitrary finite patch and restricting a
maximum independent set to one of its separately matched dominoes. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A : Finset Pt} {N : Pt → Pt → Prop} {X : Finset V} {f : State}

theorem finite_named (p : Perfect ⟨(· ∈ A),N⟩) : ∃ M, Named ⟨(· ∈ A),N⟩ M := by
  refine ⟨(edges A).filter (fun e => N e.1 e.2),fun a b => ?_⟩
  rw [mem_filter]
  exact ⟨And.right,fun g => ⟨(edge_repr ..).mpr (p.adjacent _ _ g),g⟩⟩

theorem finite_read (p : Perfect ⟨(· ∈ A),N⟩) (x : Maximum (· ∈ A) X) :
    Legal ⟨(· ∈ A),N⟩ (truth X) := by
  obtain ⟨_,m⟩ := finite_named p
  exact truth_legal p m x

theorem finite_write (p : Perfect ⟨(· ∈ A),N⟩) (l : Legal ⟨(· ∈ A),N⟩ f) :
    ∃ X, Maximum (· ∈ A) X ∧ ∀ v ∈ verts A, truth X v=f v := by
  obtain ⟨M,m⟩ := finite_named p
  refine ⟨_,selected_max p m l,fun v g => ?_⟩
  have h := selected_iff p m l v
  rw [and_iff_right ((live_repr ..).mp g),← truth_mem] at h
  exact (show ∀ a b c : Bool, (a=c ↔ b=c) → a=b by decide) _ _ _ h

theorem Chart.truth_map {c : Bool} (F : Chart c) (X : Finset V) (v : V) :
    truth (X.image F.point) (F.point v) = if truth X v then !c else c := by
  unfold truth
  have e : F.point v ∈ X.image F.point ↔ v ∈ X := by
    constructor
    · intro m
      obtain ⟨u,w,g⟩ := mem_image.mp m
      exact F.point_inj g ▸ w
    exact mem_image_of_mem _
  simp only [e,F.point_tint]
  split <;> cases v.1 <;> cases c <;> rfl

theorem domino_rows {p q : Pt} (a : Adj p q) (h : Maximum (· ∈ ({p,q} : Finset Pt)) X)
    (u) (r : u ∈ verts {p,q}) (v) (w : v ∈ verts {p,q}) : truth X u=truth X v := by
  obtain ⟨c,F,y⟩ := pair_map a
  rw [← y] at h r w
  have m := F.inverse.maximum h
  rw [F.unimage] at m
  have g (z) (e : z ∈ verts (({row 1,row 2} : Finset Pt).image F.f)) :
      Live (band 2).C (F.inverse.point z) := by
    change Live (line 2) _
    rw [← pair_line,← live_repr,← F.unimage ({row 1,row 2} : Finset Pt),← F.inverse.verts_image]
    exact mem_image_of_mem _ e
  have b : Perfect ⟨(· ∈ ({row 1,row 2} : Finset Pt)),(band 2).M⟩ := by
    rw [pair_line]
    exact band_pm (by decide)
  have d := finite_read b m
  rw [pair_line] at d
  have s := constant_band (n:=2) (by decide) d
  have z := (s _ (g _ r)).trans (s _ (g _ w)).symm
  rw [F.inverse.truth_map,F.inverse.truth_map] at z
  exact (show ∀ a b c : Bool, (if a then !c else c)=(if b then !c else c) → a=b by decide) _ _ _ z

theorem Sector.sight_perfect {Y : Type} [Fintype Y] (Q : Sector Y) (h : Q.Compact)
    {i : Y} (m : i ∈ Q.near) : HasPerfect (Q.sight i) := by
  obtain ⟨p,u,v⟩ := Q.chosen m
  obtain ⟨j,z,_⟩ := Q.sight_dir h u v
  rw [z]
  exact domino_match (next_adj p j)

theorem Sector.sight_constant {Y : Type} [Fintype Y] (Q : Sector Y) (h : Q.Compact)
    {i : Y} (m : i ∈ Q.near) (x : Maximum (· ∈ Q.sight i) X)
    (u) (r : u ∈ verts (Q.sight i)) (v) (w : v ∈ verts (Q.sight i)) :
    truth X u=truth X v := by
  obtain ⟨p,g,d⟩ := Q.chosen m
  obtain ⟨j,z,_⟩ := Q.sight_dir h g d
  rw [z] at x r w
  exact domino_rows (next_adj p j) x _ r _ w

end Hex.Honey
