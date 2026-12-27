import StepTile

/-! A strip is aligned at its rightmost, uppermost cell.  Inserting
another strip shifts the old part left and up. Three simultaneous
bounds will make the horizontal coordinate intrinsic. -/
namespace Hex.Honey.Series
open Finset

structure Plate where
  w : ℤ
  d : ℤ
  low : ℤ
  face : List Pt

def Plate.exit (P : Plate) : Pt := (P.w,-P.d)
def Plate.body (P : Plate) : Finset Pt := P.face.toFinset
def Plate.put (P : Plate) (A : Finset Pt) := P.body ∪ A.image (· - P.exit)

def Mark (w d l : ℤ) (p : Pt) : Prop :=
  -w ≤ p.1 ∧ p.1 ≤ 0 ∧ -3 ≤ p.2 ∧ p.2 ≤ d+3 ∧ -w+d-1 ≤ p.1+p.2 ∧
  p.1+p.2 ≤ 1 ∧ (p.1=0 → l ≤ p.2 ∧ p.2 ≤ 0)

instance (w d l : ℤ) (p : Pt) : Decidable (Mark w d l p) := by unfold Mark;infer_instance

structure Framed (A : Finset Pt) (w d l : ℤ) : Prop where
  first : (-w,d) ∈ A
  last : (0,0) ∈ A
  bottom : (0,l) ∈ A
  bound : ∀ p ∈ A, Mark w d l p

def Guard (P : Plate) (r : ℕ) (step : Bool) : Prop :=
  1 ≤ P.d ∧ (0 < r → 2 ≤ P.d) ∧ (if step then 4 else 3) ≤ P.w-P.d ∧
    (0,0) ∈ P.face ∧ (0,P.low) ∈ P.face ∧
    (∀ p ∈ P.face, Mark P.w P.d P.low p ∧ (step=true → -P.w < p.1)) ∧
    (step=false → (-P.w,P.d) ∈ P.face)

instance (P : Plate) (r : ℕ) (b : Bool) : Decidable (Guard P r b) := by
  unfold Guard
  infer_instance

variable {P Q : Plate} {r h k : ℕ} {w d l : ℤ} {A C : Finset Pt} {p : Pt}

theorem mem_put : p ∈ P.put A ↔ p ∈ P.body ∨ p+P.exit ∈ A := by
  rw [Plate.put,mem_union]
  apply or_congr Iff.rfl
  constructor
  · rintro h
    obtain ⟨q,h,rfl⟩ := mem_image.mp h
    simpa
  · intro h
    exact mem_image.mpr ⟨_,h,add_sub_cancel_right _ _⟩

theorem Guard.base (g : Guard P r false) : Framed P.body P.w P.d P.low := by
  obtain ⟨_,_,_,x,y,z,t⟩ := g
  exact ⟨List.mem_toFinset.mpr (t rfl),List.mem_toFinset.mpr x,List.mem_toFinset.mpr y,
    fun p u => (z _ (List.mem_toFinset.mp u)).1⟩

theorem Guard.cut (g : Guard P r true) (h : p ∈ P.body) : -P.w < p.1 :=
  (g.2.2.2.2.2.1 _ (List.mem_toFinset.mp h)).2 rfl

theorem head (a : Framed A w d l)
    (x : -P.w < p.1) : p ∈ P.put A ↔ p ∈ P.body := by
  rw [mem_put]
  have h : p+P.exit ∉ A := by
    intro h
    have y := (a.bound _ h).2.1
    simp only [Prod.fst_add,Plate.exit] at y
    omega
  exact or_iff_left h

theorem Guard.tail (g : Guard P r true)
    (x : p.1 ≤ 0) : p-P.exit ∈ P.put A ↔ p ∈ A := by
  rw [mem_put,sub_add_cancel]
  apply or_iff_right
  intro h
  have y := g.cut h
  simp only [Prod.fst_sub,Plate.exit] at y
  omega

theorem Guard.more (g : Guard P r true) (a : Framed A w d l) (e : 1 ≤ d) (u : 3 ≤ w-d) :
    Framed (P.put A) (w+P.w) (d+P.d) P.low := by
  obtain ⟨e',_,u',x,y,z,_⟩ := g
  change 4 ≤ P.w-P.d at u'
  refine ⟨mem_put.mpr (.inr ?_),mem_put.mpr (.inl (List.mem_toFinset.mpr x)),
    mem_put.mpr (.inl (List.mem_toFinset.mpr y)),?_⟩
  · have t : (-(w+P.w),d+P.d)+P.exit=(-w,d) := by
      ext <;> simp [Plate.exit]
    rw [t]
    exact a.first
  intro p h
  rcases mem_put.mp h with m|m
  · obtain ⟨b,c,i,j,r,s,v⟩ := (z _ (List.mem_toFinset.mp m)).1
    unfold Mark
    omega
  obtain ⟨b,c,i,j,r,s,_⟩ := a.bound _ m
  simp only [Prod.fst_add,Prod.snd_add,Plate.exit] at b c i j r s
  unfold Mark
  omega

structure Seed (P : Plate) (r : ℕ) : Prop where
  good : Guard P r false
  cert : ∃ S : Patch, S.C=areaOf P.body ∧ FirstTile (22+9*r) (3+r) S 0

structure Segment (P : Plate) (r : ℕ) : Prop where
  good : Guard P r true
  cert : ∃ (S : Patch) (G : V → Prop),
    S.C=areaOf (P.body.image (· + P.exit)) ∧ StepTile (35+9*r) (4+r) S G P.exit

theorem segment_of {L : List Pt}
    (g : Guard P r true) (c : P.face=L.map (· - P.exit))
    (v : ∃ (S : Patch) (G : V → Prop), S.C=areaOf L.toFinset ∧
      StepTile (35+9*r) (4+r) S G P.exit) : Segment P r := by
  obtain ⟨S,G,m,n⟩ := v
  refine ⟨g,S,G,?_,n⟩
  rw [m,Plate.body,c]
  apply congrArg areaOf
  ext p
  simp only [mem_image,List.mem_toFinset,List.mem_map]
  constructor
  · intro h
    exact ⟨_,⟨_,h,rfl⟩,sub_add_cancel _ _⟩
  rintro ⟨_,⟨x,h,rfl⟩,rfl⟩
  simpa

theorem Segment.add (g : Segment P r)
    (h0 : ∃ S : Patch, S.C=areaOf A ∧ FirstTile h k S 0) :
    ∃ S : Patch, S.C=areaOf (P.put A) ∧ FirstTile (h+(35+9*r)) (k+(4+r)) S 0 := by
  obtain ⟨U,hu,t⟩ := h0
  obtain ⟨Z,G,hz,v⟩ := g.cert
  refine ⟨_,?_,t.add_block v⟩
  funext p
  apply propext
  change (U.C (p - -P.exit) ∨ Z.C (p - -P.exit)) ↔ p ∈ P.put A
  rw [hu,hz,sub_neg_eq_add,mem_put]
  simp [areaOf,or_comm]

end Hex.Honey.Series
