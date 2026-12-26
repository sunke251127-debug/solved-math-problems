import ReflectGrid
import AllSizes
namespace Hex.Honey.Reflect
open Cases13 Finset
attribute [local instance 2500] Hex.Table.bounded
variable {P : Patch} {k l h r : ℕ}


def safe (a : Pt) :=
  a.1+a.2 ≤ 1 ∧ (0 ≤ a.1+a.2 → a.1 ≤ 0 ∧ (a.1=0 → a.2 ≤ 0))

def inlet := tr (-2) 0
def mate := tw (-2) 0

theorem inlet_matched : t2.patch.M inlet mate :=
  ⟨t2.index (B inlet),by decide +kernel⟩

theorem end_safe : ∀ p, t2.patch.C p → safe p := by
  have u : ∀ i, safe (t2.cell i) := by unfold safe;decide +kernel
  rintro _ ⟨i,rfl⟩
  exact u i

theorem holds_two : WhiteFixed t2.patch 2 inlet 0 := by
  have vv : ∀ i : Fin 8, alternative i false (t2.block (B inlet))=false ∧
      alternative i false (t2.block (B 0))=false := by decide +kernel
  intro S sz
  have atMost : ∃ i : Fin 8, ∀ v ∈ S, t2.block v=i := by
    rcases S.eq_empty_or_nonempty with r|⟨v,m⟩
    · exact ⟨0,by simp [r]⟩
    refine ⟨t2.block v,?_⟩
    intro x h
    exact congrArg t2.block ((card_le_one.mp (show S.card ≤ 1 by omega)) x h v m)
  obtain ⟨i,uniq⟩ := atMost
  obtain ⟨ok,yes,no⟩ := two_sides i false
  let j : Fin 8 := if i=6 then 7 else 6
  have diff : alternative i false j=true := Bool.eq_true_of_not_eq_false no
  obtain ⟨lv,rep⟩ := t2.rep proof13 j
  refine ⟨_,t2.write proof13 ok,?_,⟨_,lv,?_⟩,(vv i).1,(vv i).2⟩
  · intro v m _
    rw [Function.comp_apply,uniq _ m,yes]
  · rw [Function.comp_apply,rep,diff]

theorem rear (p) (h : (t2.patch.C ∘ tr (-2)) p) :
    1 ≤ p.1+p.2 ∧ 1 ≤ p.1 ∧ (p.1=1 → 0 ≤ p.2) := by
  have cert : ∀ i, -3 ≤ (t2.cell i).1+(t2.cell i).2 ∧ -1 ≤ (t2.cell i).2 ∧
      ((t2.cell i).2= -1 → -2 ≤ (t2.cell i).1) := by decide +kernel
  obtain ⟨i,e⟩ := h
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  simp only [tr] at a b
  have := cert i
  omega

theorem rear_line : lineStart (t2.patch.C ∘ tr (-2)) 0 := by
  constructor
  · exact ⟨t2.atTag (tr (-2) (0+x)),by decide +kernel⟩
  · exact fun p m => (rear p m).2

theorem limits_sum {C : Cells} {v} (h : Live C v) :
    ∃ a, C a ∧ a.1+a.2-1 ≤ v.2.1+v.2.2 ∧ v.2.1+v.2.2 ≤ a.1+a.2 ∧
       ∀ D : Cells, D a → Live D v := by
  have k : ∀ i : I,
    (-1 ≤ (offsets i).1.1+(offsets i).1.2 ∧ (offsets i).1.1+(offsets i).1.2 ≤ 0) ∧
    (-1 ≤ (offsets i).2.1+(offsets i).2.2 ∧ (offsets i).2.1+(offsets i).2.2 ≤ 0) := by
    decide +kernel
  obtain ⟨p,q,⟨a,m,i,rfl,rfl⟩,rfl|rfl⟩ := h
  · refine ⟨a,m,?_,?_,fun _ u => black (q:=a+(offsets i).2) ⟨_,u,i,rfl,rfl⟩⟩ <;>
      simp only [B,Prod.fst_add,Prod.snd_add] <;> have := (k i).1 <;> omega
  · refine ⟨a,m,?_,?_,fun _ u => white (p:=a+(offsets i).1) ⟨_,u,i,rfl,rfl⟩⟩ <;>
      simp only [W,Prod.fst_add,Prod.snd_add] <;> have := (k i).2 <;> omega

theorem fits (u : P.M 0 0) (g : ∀ a, P.C a → safe a) :
    Joint (rev (-2) P) t2.patch inlet mate := by
  refine ⟨rev_pair (-2) u,inlet_matched,?_⟩
  intro v l r
  have a : Live P.C (tv 2 v) := awayV (-2) l
  have b : Live (t2.patch.C ∘ tr (-2)) (tv 2 v) := towardV 2 r
  obtain ⟨p,m,_,e,atp⟩ := limits_sum a
  obtain ⟨q,n,d,_⟩ := limits_sum b
  have := (rear q n).1
  have bound : 0 ≤ p.1+p.2 := by omega
  rcases g p m with ⟨_,k⟩
  have c : lineEnd (fun a => a=p ∨ a=0) 0 := by
    refine ⟨.inr rfl,?_⟩
    rintro a (rfl|rfl)
    · exact k bound
    · simp
  rcases crossing c rear_line (atp _ (.inl rfl)) b with h|h
  · exact .inl ((tv_back 2 v).symm.trans (congrArg (tv (-2)) h))
  · exact .inr ((tv_back 2 v).symm.trans (congrArg (tv (-2)) h))
end Hex.Honey.Reflect
