import FrameBook
import AcceptContacts

/-! Correctness of relabeling. In a finite set, a surjection is already a bijection. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped Classical
variable {D : World} {w : List ℕ} {i j : D.Area} {t u : D.Gate}
variable (P : Numbering D w)

variable {p : List ℕ}

def Realizes (D : World) (u : Frame) : Prop :=
  ∃ Q : Numbering D u.1, stack u.2=actualBook Q

def change (P : Numbering D w) (h : lawful w p) : Numbering D w where
  idx i := rename p (P.idx i)
  inj := by
    let f : Fin w.length → Fin w.length := fun i =>
      ⟨rename p i.val,(h i.val (List.mem_range.mpr i.isLt)).1⟩
    have y : Function.Surjective f := by
      intro j
      obtain ⟨l,m,e⟩ := (h j.val (List.mem_range.mpr j.isLt)).2.2
      exact ⟨⟨l,List.mem_range.mp m⟩,Fin.ext e⟩
    have d := Finite.injective_iff_surjective.mpr y
    intro i j e
    have t : f ⟨P.idx i,P.loc i⟩=f ⟨P.idx j,P.loc j⟩ := Fin.ext e
    exact P.inj (congrArg Fin.val (d t))
  loc i := (h _ (List.mem_range.mpr (P.loc i))).1
  full i m := by
    obtain ⟨y,r,v⟩ := (h _ (List.mem_range.mpr m)).2.2
    obtain ⟨j,rfl⟩ := P.full y (List.mem_range.mp r)
    exact ⟨j,v⟩
  cell i := (h _ (List.mem_range.mpr (P.loc i))).2.1.trans (P.cell i)

theorem altered (h : lawful w p) :
    actualBook (change P h)=(actualBook P).map (rekey p) := by
  rw [actualBook,actualBook,Multiset.map_map]
  have x : record (change P h)=rekey p ∘ record P := by
    funext t
    rw [Function.comp_apply,rekey,record,record,Multiset.map_map]
    rfl
  rw [x]

def complete (rows : List Frame) (w : List ℕ) (n : ℕ) : Prop :=
  ∀ L ∈ allBooks w n, select w L=true → ∀ D : World, ∀ Q : Numbering D w,
    stack L=actualBook Q → ∃ x ∈ rows, Realizes D x

theorem of_steps {rows : List Frame} {n : ℕ} {z : List Step}
    (b : checked rows w n z) : complete rows w n := by
  intro L m c E Q e
  have f : L ∈ (allBooks w n).filter (select w) := List.mem_filter.mpr ⟨m,c⟩
  rw [b.1] at f
  obtain ⟨x,v,rfl⟩ := List.mem_map.mp f
  obtain ⟨l,t,k⟩ := b.2 x v
  exact ⟨_,l,change Q t,k.trans ((congrArg (Multiset.map (rekey x.2.2)) e).trans
    (altered Q t).symm)⟩

end Hex.Honey.Books
