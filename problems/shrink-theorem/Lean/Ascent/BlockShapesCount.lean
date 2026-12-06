import Ascent.BlockShapesInverse
import Ascent.BlockShapesSlots
import Mathlib.Data.List.Nodup

namespace Ascent.BlockInsertion

private theorem shape_zero (w : List Nat) : IsBlockShape 0 w ↔ w = [0] := by
  constructor
  · intro h
    cases w with
    | nil => exact False.elim (by simpa using h.head)
    | cons a s =>
      have ha : a = 0 := by simpa using h.head
      subst a
      cases s with
      | nil => rfl
      | cons b s =>
        have hb := (h.support b).mp (by simp)
        have hn := (List.isChain_cons_cons.mp h.compact).1
        omega
  · rintro rfl
    exact ⟨rfl,by simp,by simp,by
      intro a c h hs
      have := hs.length_le
      simp at this⟩

def children (w : List Nat) : List (List Nat) := (slots w).map Mark.child

private theorem gain_zero_or_one (g : Mark) : g.gain = 0 ∨ g.gain = 1 := by
  unfold Mark.gain
  split
  · simp
  · split
    · simp
    · split <;> simp

theorem shape_bounds {d : Nat} {w : List Nat} (h : IsBlockShape d w) :
    w.length ≤ 2*d+1 ∧ ascents w ≤ d := by
  induction d generalizing w with
  | zero =>
    obtain rfl := (shape_zero w).mp h
    simp [ascents,risesFrom]
  | succ d ih =>
    obtain ⟨g,hg,rfl⟩ := exists_mark h
    obtain ⟨hl,hk⟩ := ih hg
    rw [g.child_length,g.child_ascents]
    have := gain_zero_or_one g
    split <;> constructor <;> omega

/-- An enumeration in which every shape appears once. -/
def shapes : Nat → List (List Nat)
  | 0 => [[0]]
  | d+1 => (shapes d).flatMap children

theorem mem_shapes (d : Nat) (w : List Nat) : w ∈ shapes d ↔ IsBlockShape d w := by
  induction d generalizing w with
  | zero => simp [shapes,shape_zero]
  | succ d ih =>
    simp only [shapes,List.mem_flatMap,children,List.mem_map]
    constructor
    · rintro ⟨u,hu,g,hg,rfl⟩
      exact g.child_shape ((mem_slots _ _).mp hg ▸ (ih u).mp hu)
    · intro h
      obtain ⟨g,hg,he⟩ := exists_mark h
      exact ⟨g.parent,(ih _).mpr hg,g,(mem_slots _ _).mpr rfl,he⟩

theorem shapes_nodup (d : Nat) : (shapes d).Nodup := by
  induction d with
  | zero => simp [shapes]
  | succ d ih =>
    rw [shapes,List.nodup_flatMap]
    have regular {u : List Nat} (hu : u ∈ shapes d) {g : Mark} (hg : g ∈ slots u) :
        g.noEqualNext := g.parent_noEqualNext (((mem_slots _ _).mp hg) ▸ ((mem_shapes _ _).mp hu).compact)
    constructor
    · intro u hu
      exact (slots_nodup u).map_on (fun x hx y hy he => Mark.eq_of_child_eq (regular hu hx) (regular hu hy) he)
    · apply (List.Pairwise.and_mem.mp ih).imp
      rintro u v ⟨hu,hv,hne⟩ x hx hy
      obtain ⟨a,ha,rax⟩ := List.mem_map.mp hx
      obtain ⟨b,hb,rbx⟩ := List.mem_map.mp hy
      have hmark := Mark.eq_of_child_eq (regular hu ha) (regular hv hb) (rax.trans rbx.symm)
      exact hne (((mem_slots _ _).mp ha).symm.trans ((congrArg Mark.parent hmark).trans ((mem_slots _ _).mp hb)))

/-- Transpose of the three updates in formula (2), tested against an arbitrary weight. -/
def step (f : Nat → Nat → Nat) (l k : Nat) : Nat :=
  (k+1)*f (l+1) k + (l-1-k)*f (l+1) (k+1) + l*f (l+2) (k+1)

def mass (d : Nat) (f : Nat → Nat → Nat) : Nat :=
  ((shapes d).map (fun w => f w.length (ascents w))).sum

private theorem children_mass (a : Nat) (s : List Nat) (f : Nat → Nat → Nat) :
    ((children (a::s)).map (fun w => f w.length (ascents w))).sum =
      step f (a::s).length (ascents (a::s)) := by
  let w := a::s
  let l := w.length
  let k := ascents w
  let A := f (l+1) k
  let B := f (l+1) (k+1)
  let C := f (l+2) (k+1)
  have he : ((children w).map (fun v => f v.length (ascents v))) = (slots w).map (weight A B C) := by
    rw [children, List.map_map]
    apply List.map_congr_left
    intro g hg
    have hp := (mem_slots g w).mp hg
    simp only [Function.comp_apply,Mark.child_length,Mark.child_ascents,hp]
    have hg' := gain_zero_or_one g
    cases hd : g.double with
    | false => rcases hg' with hz | hz <;> simp [hd,hz,weight,A,B,l,k]
    | true =>
      have hz : g.gain = 1 := by simp [Mark.gain,hd]
      simp [hd,hz,weight,C,l,k]
  rw [show a::s = w from rfl,he]
  simpa [w,step,A,B,C,k,l,ascents] using sum_slots a s A B C

theorem mass_succ (d : Nat) (f : Nat → Nat → Nat) : mass (d+1) f = mass d (step f) := by
  have aux (ws : List (List Nat)) (hn : ∀ w ∈ ws, w ≠ []) :
      (((ws.flatMap children).map (fun w => f w.length (ascents w))).sum) =
        (ws.map (fun w => step f w.length (ascents w))).sum := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      cases w with
      | nil => exact (hn [] (by simp) rfl).elim
      | cons a s =>
        have ht := ih (fun u hu => hn u (List.mem_cons_of_mem _ hu))
        simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
          children_mass,ht]
  exact aux _ (fun w hw hn => by
    have h := ((mem_shapes d w).mp hw).head
    simp [hn] at h)

/-- A fixed-size coefficient computed solely by length and ascent statistics. -/
def coefficient (d l k : Nat) : Nat :=
  (step^[d]) (fun x y => if x=l ∧ y=k then 1 else 0) 1 0

theorem mass_eq_iterate (d : Nat) (f : Nat → Nat → Nat) :
    mass d f = (step^[d]) f 1 0 := by
  induction d generalizing f with
  | zero => simp [mass,shapes,ascents,risesFrom]
  | succ d ih => rw [mass_succ,ih,Function.iterate_succ_apply]

/-- The finite class for one entry of the block kernel. -/
def shapeSet (d l k : Nat) : Finset (List Nat) :=
  ((shapes d).filter fun w => decide (w.length = l ∧ ascents w = k)).toFinset

theorem mem_shapeSet {d l k : Nat} {w : List Nat} :
    w ∈ shapeSet d l k ↔ IsBlockShape d w ∧ w.length = l ∧ ascents w = k := by
  simp [shapeSet,mem_shapes]

theorem coefficient_eq_card (d l k : Nat) :
    coefficient d l k = (shapeSet d l k).card := by
  unfold shapeSet
  rw [List.toFinset_card_of_nodup ((shapes_nodup d).filter _)]
  unfold coefficient
  rw [← mass_eq_iterate]
  unfold mass
  generalize shapes d = ws
  induction ws with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x.length = l ∧ ascents x = k <;> simp [h,ih,Nat.add_comm]

end Ascent.BlockInsertion
