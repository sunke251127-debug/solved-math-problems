import Mesh
namespace Hex.Honey

structure Links (m d : ℕ) where
  src : Fin d → Fin m
  dst : Fin d → Fin m

def Links.Valid {m d} (E : Links m d) (g : Fin m → Bool) :=
  ∀ i, g (E.src i)=true → g (E.dst i)=true

structure QuotientData (h n m d : ℕ) extends Mesh h n where
  links : Links m d
  group : Fin n → Fin m
  leader : Fin m → Fin n
  pred : Bool → Fin n → Fin n
  height : Bool → Fin n → ℕ
  treeFace : Bool → Fin n → Fin h
  treeSide : Bool → Fin n → Fin 6
  sideArc : Fin h → Fin 6 → Fin d
  witness : Fin d → Fin h
  along : Fin d → Fin 6

namespace QuotientData
variable {h n m d : ℕ} (T : QuotientData h n m d)

def Paths : Prop := ∀ rev : Bool, ∀ i,
  let j := T.pred rev i
  let c := T.treeFace rev i
  let a := T.treeSide rev i
  i=T.leader (T.group i) ∨
   (T.height rev j < T.height rev i ∧ T.group j=T.group i ∧
    T.idAt c a true = (if rev then j else i) ∧ T.idAt c a false = (if rev then i else j))

def Project : Prop := ∀ c a,
  let l := T.group (T.idAt c a true)
  let r := T.group (T.idAt c a false)
  let e := T.sideArc c a
  l=r ∨ (l=T.links.src e ∧ r=T.links.dst e)

def Exact : Prop :=
  (∀ b, T.group (T.leader b) = b) ∧
  (∀ i, T.group (T.idAt (T.witness i) (T.along i) true) = T.links.src i ∧
     T.group (T.idAt (T.witness i) (T.along i) false) = T.links.dst i)

structure Good : Prop where
  valid : T.Verified
  paths : T.Paths
  project : T.Project
  exact : T.Exact

def block (v : V) := T.group (T.index v)
def representative (b : Fin m) := B (T.pt (T.leader b) true)

theorem reach (t : T.Paths) {g : Fin n → Bool} (a : T.Monotone g) (rev : Bool) (i : Fin n) :
    if rev then (g (T.leader (T.group i))=true → g i=true)
    else (g i=true → g (T.leader (T.group i))=true) := by
  rcases t rev i with e|⟨lt,eq,u,v⟩
  · rw [← e]
    simp
  have b := a (T.treeFace rev i) (T.treeSide rev i)
  rw [u,v] at b
  have j := reach t a rev (T.pred rev i)
  rw [eq] at j
  cases rev
  · exact fun x => j (b x)
  · exact fun x => b (j x)
termination_by T.height rev i

theorem rep (t : T.Good) (b : Fin m) :
    Live T.inside (T.representative b) ∧ T.block (T.representative b)=b := by
  refine ⟨black (T.toMesh.exists_pair t.valid _),?_⟩
  unfold block representative B
  rw [t.valid.1,t.exact.1]

theorem read (t : T.Good) (f : State) (a : Legal T.patch f) :
    ∃ g, T.links.Valid g ∧ ∀ v, Live T.inside v → f v=g (T.block v) := by
  obtain ⟨g,mn,eq⟩ := T.toMesh.read t.valid _ a
  have same (i) : g i = g (T.leader (T.group i)) :=
    Bool.eq_iff_iff.mpr ⟨T.reach t.paths mn false i,T.reach t.paths mn true i⟩
  refine ⟨g ∘ T.leader,?_,fun v hv => (eq v hv).trans (same _)⟩
  intro i
  have l := mn (T.witness i) (T.along i)
  rw [same (T.idAt _ _ true),same (T.idAt _ _ false),
      (t.exact.2 i).1,(t.exact.2 i).2] at l
  exact l

theorem write (t : T.Good) {g : Fin m → Bool} (a : T.links.Valid g) :
    Legal T.patch (g ∘ T.block) := by
  apply T.toMesh.write t.valid (g:=g ∘ T.group)
  intro c w
  simp only [Function.comp_apply]
  rcases t.project c w with e|⟨u,v⟩
  · rw [e];exact id
  · rw [u,v]
    exact a _
end QuotientData
end Hex.Honey
