import PriceReading
import LeafRules

/-! Recover the two sides of a five-region path directly from a
reading. All four gates are genuine binary joints. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j h r : D.Area} {t u v : D.Gate} {k d e p : ℕ}
set_option maxHeartbeats 1800000

-- The predicate records exactly which outer tips are allowed.
-- All geometry uses the size and the exclusion from the hubs.
-- Expose the width also for a short tip on the path at order nine.
structure Leg (j : D.Area) (t : D.Gate) (d : ℕ)
    (P : D.Area → Prop := fun i => D.LeafFee i d) (width : ℕ := 22+9*d) where
  hub : D.Area
  tip : D.Area
  post : D.Gate
  link : t ∈ D.joint j
  inner : t ∈ D.joint hub
  small : hub ∈ D.hubs
  edge : D.JoinAt hub tip post
  leaf : P tip
  outside : tip ∉ D.hubs
  area : (D.clip tip).card=width
  apart : tip ≠ j
  diff : hub ≠ j
  color : D.hue t.val ≠ D.hue post.val
  ports : D.joint hub={t,post}
  pair : D.numRegion t=2

theorem both_hues_at (q : D.DistinctHues h) (x : t ∈ D.joint h) (y : u ∈ D.joint h)
    (n : D.hue t.val ≠ D.hue u.val) : D.joint h={t,u} := by
  refine Subset.antisymm ?_ (insert_subset x (singleton_subset_iff.mpr y))
  intro v z
  have w : D.hue v.val=D.hue t.val ∨ D.hue v.val=D.hue u.val :=
    (by decide : ∀ a b c : Bool, b ≠ c → a=b ∨ a=c) _ _ _ n
  exact mem_insert.mpr (w.imp (q _ z _ x) (fun e => mem_singleton.mpr (q _ z _ y e)))

theorem consecutive_hues (a : D.Binary) (q : D.DistinctHues h) (x : t ∈ D.joint h)
    (y : u ∈ D.joint h) (s : t ∈ D.joint i) (r : u ∈ D.joint j)
    (e : i ≠ h) (f : j ≠ h) (g : i ≠ j) :
    D.hue t.val ≠ D.hue u.val := by
  intro eq
  obtain rfl := q _ x _ y eq
  have w := D.at_area.mpr (D.at_joint.mp r).1
  rw [D.neighbours_of a x s e.symm,mem_insert,mem_singleton] at w
  exact g (w.resolve_left f).symm

theorem binary_joint (a : D.Binary) (h : t ∈ D.joint i) : D.numRegion t=2 := by
  have g := a t
  rw [D.area_card] at g
  exact le_antisymm g (D.at_joint.mp h).2

theorem leg_front {L : List D.Area} (hk : 7≤k) (a : Optimal D.A k)
    (q : ∀ i, D.PathSite i) (z : D.Traversal 2 (i::h::j::L)) (f : D.fee i=d) :
    (∃ t, ∃ l : D.Leg j t d, l.hub=h) ∧ j ∉ D.hubs := by
  obtain ⟨u,w,b⟩ := D.first_block hk a q z
  have y := D.path_kinds (by omega) a q
  obtain ⟨⟨n,v,s,o⟩,g⟩ := List.isChain_cons_cons.mp z.linear
  rw [w,mem_singleton] at s
  subst v
  obtain ⟨m,t,x,p⟩ := g.rel_head
  have r : i ≠ j := by
    intro h
    exact (List.nodup_cons.mp z.simple).1 (by simp [h])
  have iw : u ∈ D.joint i := by rw [w];simp
  have e : i ∉ D.hubs := of_decide_eq_false b
  have u₀ := (y.opposite o iw n.symm).mpr e
  have h₀ := D.consecutive_hues y.binary (q _).unique x o p iw m.symm n r.symm
  refine ⟨⟨t,⟨h,i,u,p,x,u₀,⟨n,w,o,D.binary_joint y.binary o⟩,⟨q i,e,f⟩,e,
    (D.leaf_rates (by omega) a (i:=i) (d:=d) ⟨q i,e,f⟩).1,r,m,h₀,
    D.both_hues_at (q h).unique x o h₀,D.binary_joint y.binary x⟩,rfl⟩,
    (y.opposite x p m).mp u₀⟩

def SpanPath (d p e : ℕ) : Prop :=
  ∃ j t u, D.LeafFee j p ∧ Nonempty (D.Leg j t d) ∧ Nonempty (D.Leg j u e) ∧
    D.hue t.val ≠ D.hue u.val

theorem span_path (hk : 7≤k) (a : Optimal D.A k) (q : ∀ i, D.PathSite i)
    (w : D.Reading 2 [d,p,e]) : D.SpanPath d p e := by
  obtain ⟨L,z,f⟩ := w
  have l : L.length=5 := z.size
  match L with
  | [i,h,j,g,b] =>
    simp only [List.map_cons,List.map_nil,List.intersperse_cons₂,List.cons.injEq] at f
    have l₀ : D.fee i=d := by simpa using f.1
    have l₁ : D.fee j=p := by simpa using f.2.2.1
    have l₂ : D.fee b=e := by simpa using f.2.2.2.2
    obtain ⟨⟨t,x,hx⟩,a₀⟩ := D.leg_front hk a q z l₀
    have y : D.Traversal 2 [b,g,j,h,i] := z.other
    obtain ⟨⟨u,r,hr⟩,_⟩ := D.leg_front hk a q y l₂
    refine ⟨j,t,u,⟨q _,a₀,l₁⟩,⟨x⟩,⟨r⟩,?_⟩
    refine D.consecutive_hues (D.path_kinds (by omega) a q).binary (q _).unique
      x.link r.link x.inner r.inner x.diff r.diff ?_
    rw [hx,hr]
    exact fun h => (List.nodup_cons.mp (List.nodup_cons.mp z.simple).2).1 (by simp [h])
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at l

end Hex.Honey.World
