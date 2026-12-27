import Plates

/-! Rigidity from the three coordinate spans. In sufficiently long
assemblies the first span is the unique maximum. We only need to
distinguish the signs of the corresponding coordinate. -/
namespace Hex.Honey.Series
open Finset
variable {A C E : Finset Pt} {w d l u v t : ℤ} {c : Bool}

structure Long (A : Finset Pt) (w d l : ℤ) : Prop extends Framed A w d l where
  tall : 2 < d
  broad : 6 < w-d

def Parallel (A C : Finset Pt) := ∃ c, ∃ F : Chart c,
  C=A.image F.f ∧ ∀ p, (F.f p).1=p.1

def Backward (A C : Finset Pt) (w : ℤ) := ∃ c, ∃ F : Chart c,
  C=A.image F.f ∧ ∀ p, (F.f p).1= -w-p.1

def reflectAt (l : ℤ) (p : Pt) : Pt := (p.1,l-p.1-p.2)

theorem reflect_twice (l : ℤ) (p : Pt) : reflectAt l (reflectAt l p)=p := by
  ext <;> simp [reflectAt]

theorem Backward.pair (a : Backward A C w) (b : Backward A E w) : Parallel C E := by
  obtain ⟨_,F,rfl,h⟩ := a
  obtain ⟨_,G,rfl,j⟩ := b
  refine ⟨_,G.comp F.inverse,?_,?_⟩
  · rw [image_image]
    simp [Chart.comp,Function.comp_def,F.undo]
  intro p
  obtain ⟨q,rfl⟩ := F.onto p
  change (G.f (F.inverse.f _)).1=_
  rw [F.undo,j,h]

theorem axes (F : Chart c) :
    (∀ p, (F.f p).1=(F.f 0).1+p.1) ∨
    (∀ p, (F.f p).1=(F.f 0).1-p.1) ∨
    (∀ p, (F.f p).1=(F.f 0).1+p.2) ∨
    (∀ p, (F.f p).1=(F.f 0).1-p.2) ∨
    (∀ p, (F.f p).1=(F.f 0).1+p.1+p.2) ∨
    (∀ p, (F.f p).1=(F.f 0).1-p.1-p.2) := by
  obtain ⟨⟨z,i,b⟩,e⟩ := F.poses
  rw [e]
  rcases (show ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by decide +kernel) i with
    rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;>
    simp [Pose.map,Chart.rot,sub_eq_add_neg,add_assoc,add_comm,add_left_comm]

theorem Long.axis (a : Long A w d l) (b : Long C u v t) (F : Chart c) (e : C=A.image F.f) :
    u ≤ w ∧ (w ≤ u → Parallel A C ∨ Backward A C w) := by
  obtain ⟨p,m,h⟩ := mem_image.mp (e ▸ b.last : (0,0) ∈ A.image F.f)
  obtain ⟨q,n,j⟩ := mem_image.mp (e ▸ b.first : (-u,v) ∈ A.image F.f)
  have h1 : (F.f p).1=0 := congrArg Prod.fst h
  have j1 : (F.f q).1= -u := congrArg Prod.fst j
  have z : (F.f 0).1 ≤ 0 :=
    (b.bound _ (e.symm ▸ mem_image_of_mem F.f a.last)).2.1
  obtain ⟨p1,p2,p3,p4,p5,p6,_⟩ := a.bound _ m
  obtain ⟨q1,q2,q3,q4,q5,q6,_⟩ := a.bound _ n
  have := a.broad
  have := a.tall
  rcases axes F with r|r|r|r|r|r
  · rw [r] at h1 j1
    exact ⟨by omega,fun _ => .inl ⟨_,F,e,fun x => by rw [r];omega⟩⟩
  · rw [r] at h1 j1
    exact ⟨by omega,fun _ => .inr ⟨_,F,e,fun x => by rw [r];omega⟩⟩
  all_goals rw [r] at h1 j1; omega

theorem Long.sign (a : Long A w d l) (b : Long C u v t) (e : Congruent A C) :
    w=u ∧ (Parallel A C ∨ Backward A C w) := by
  obtain ⟨_,F,h⟩ := e
  have s := a.axis b F h
  obtain ⟨_,G,k⟩ := Congruent.symm ⟨_,F,h⟩
  have r := (b.axis a G k).1
  exact ⟨le_antisymm r s.1,s.2 r⟩

theorem latitude (F : Chart c) (h : ∀ p, (F.f p).1=p.1) :
    (∀ p, (F.f p).2=(F.f 0).2+p.2) ∨ (∀ p, (F.f p).2=(F.f 0).2-p.1-p.2) := by
  obtain ⟨⟨z,i,b⟩,e⟩ := F.poses
  rw [e] at h ⊢
  have h1 := h (1,0)
  have h0 := h (0,0)
  have h2 := h (0,1)
  rcases (show ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by decide +kernel) i with
    rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;>
    simp [Pose.map,Chart.rot,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] at h0 h1 h2 ⊢ <;>
    omega

theorem Parallel.forms (g : Parallel A C) (a : Framed A w d l) (b : Framed C u v t) :
    C=A ∨ C=A.image (reflectAt l) := by
  obtain ⟨_,F,e,x⟩ := g
  have go (p : Pt) (m : p ∈ A) (u : p.1=0) : (F.f p).2 ≤ 0 :=
    ((b.bound _ (e.symm ▸ mem_image_of_mem F.f m)).2.2.2.2.2.2 ((x p).trans u)).2
  obtain ⟨p,m,r⟩ := mem_image.mp (e ▸ b.last : (0,0) ∈ A.image F.f)
  have x0 : p.1=0 := (x p).symm.trans (congrArg Prod.fst r)
  have y0 : (F.f p).2=0 := congrArg Prod.snd r
  have u := (a.bound _ m).2.2.2.2.2.2 x0
  rcases latitude F x with f|f
  · have t := go (0,0) a.last rfl
    change (F.f 0).2 ≤ 0 at t
    rw [f] at y0
    have v : F.f=id := by
      funext q
      exact Prod.ext (x q) (by rw [f];change _=q.2;omega)
    left
    rw [e,v,image_id]
  have t := go (0,l) a.bottom rfl
  rw [f] at y0 t
  have v : F.f=reflectAt l := by
    funext q
    exact Prod.ext (x q) (by rw [f];unfold reflectAt;simp only;omega)
  right
  rw [e,v]

end Hex.Honey.Series
