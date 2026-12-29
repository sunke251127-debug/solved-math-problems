import ShortKind
import ForksWithHub
import SixPairs
import SixKeys
import ClassCount

/-! The catalogue of six as an unconditional lower bound, and
coverage of every system whose decomposition has at least two regions. -/
namespace Hex.Honey
open Grow Finset Charge
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace Grow
variable {k n : ℕ} {Z S T : Stock} {a : List ℤ} {A : Finset Pt}

theorem IdentifiesList.lower (h : IdentifiesList Z a k) (d : a.Nodup) (e : a.length=n) :
    n ≤ N k := by
  have nd : (Z.map localKey).Nodup := h.key.symm ▸ d
  rw [← e,← h.size]
  apply N_iff.mpr
  refine ⟨fun i => (Z.get i).toFinset,fun _ => (h.valid _ (List.get_mem Z _)).1,?_⟩
  intro i j c
  have v : localKey (Z.get i)=localKey (Z.get j) := by
    rw [local_exact (h.valid _ (List.get_mem _ i)).2,local_exact (h.valid _ (List.get_mem _ j)).2]
    exact c.angular
  apply Fin.ext
  apply (nd.getElem_inj_iff (i:=i.val) (j:=j.val) (hi:=by simp) (hj:=by simp)).mp
  simpa using v

theorem six_lower : 4309 ≤ N 6 :=
  sixAll_valid.lower six_different six_length

theorem six_label_unique {v w : SixLabel}
    (x : Within v.stock A) (y : Within w.stock A) : v=w :=
  six_labels.unique six_different _ (by cases v <;> decide) _ (by cases w <;> decide) _ x y

theorem Within.adjoinRight (T : Stock) (x : Within S A) : Within (S++T) A := by
  obtain ⟨B,m,y⟩ := x
  exact ⟨B,List.mem_append.mpr (.inl m),y⟩

theorem Within.adjoinLeft (S : Stock) (x : Within T A) : Within (S++T) A := by
  obtain ⟨B,m,y⟩ := x
  exact ⟨B,List.mem_append.mpr (.inr m),y⟩

theorem SixLabel.in_multi (v : SixLabel) (ne : v≠.solo) (x : Within v.stock A) :
    Within sixMulti A := by
  cases v
  · exact (ne rfl).elim
  · exact (x.adjoinRight Bar7.family).adjoinRight sixThree
  · exact (x.adjoinLeft Bar5.family).adjoinRight sixThree
  · exact ((x.adjoinRight sixJ).adjoinRight sixShort).adjoinLeft sixTwo
  · exact ((x.adjoinLeft sixH).adjoinRight sixShort).adjoinLeft sixTwo
  · exact ((x.adjoinRight sixMiddle).adjoinLeft sixHub).adjoinLeft sixTwo
  · exact ((((((x.adjoinRight sixB).adjoinRight sixC).adjoinRight sixD).adjoinRight sixE).adjoinLeft
      Store6x34.family).adjoinLeft sixHub).adjoinLeft sixTwo
  · exact ((((((x.adjoinLeft sixA).adjoinRight sixC).adjoinRight sixD).adjoinRight sixE).adjoinLeft
      Store6x34.family).adjoinLeft sixHub).adjoinLeft sixTwo
  · exact (((((x.adjoinLeft (sixA++sixB)).adjoinRight sixD).adjoinRight sixE).adjoinLeft
      Store6x34.family).adjoinLeft sixHub).adjoinLeft sixTwo
  · exact ((((x.adjoinLeft (sixA++sixB++sixC)).adjoinRight sixE).adjoinLeft
      Store6x34.family).adjoinLeft sixHub).adjoinLeft sixTwo
  · exact (((x.adjoinLeft (sixA++sixB++sixC++sixD)).adjoinLeft
      Store6x34.family).adjoinLeft sixHub).adjoinLeft sixTwo

theorem SixLabel.in_all (v : SixLabel) (x : Within v.stock A) : Within sixAll A := by
  by_cases n : v=.solo
  · subst v
    exact x.adjoinRight sixMulti
  exact (v.in_multi n x).adjoinLeft SoloStock.family

end Grow
namespace World
variable (D : World)

def SixKind : SixLabel → Prop
  | .solo => Fintype.card D.Area=1
  | .five => D.DoubleOrder 5 8
  | .seven => D.DoubleOrder 7 6
  | .hub2 => D.HubOrder 2 8
  | .hub4 => D.HubOrder 4 6
  | .twin => D.TwoMiddle
  | .a => D.SixMiddle best3_0
  | .b => D.SixMiddle best3_1
  | .c => D.SixMiddle best3_2
  | .d => D.SixMiddle best3_3
  | .e => D.SixMiddle other3_0

theorem six_kind (a : Optimal D.A 6) : ∃ v, D.SixKind v := by
  rcases D.six_profiles a with z|z|z|z|z|z
  · exact ⟨.solo,z⟩
  · exact ⟨.five,z⟩
  · exact ⟨.seven,z⟩
  · exact ⟨.hub2,z⟩
  · exact ⟨.hub4,z⟩
  rcases D.short_kind a z with e|e|e|e|e|e
  · exact ⟨.twin,e⟩
  · exact ⟨.a,e⟩
  · exact ⟨.b,e⟩
  · exact ⟨.c,e⟩
  · exact ⟨.d,e⟩
  exact ⟨.e,e⟩

theorem six_multi_kind (a : Optimal D.A 6) (v : SixLabel) (ne : v≠.solo) (p : D.SixKind v) :
    Within v.stock D.A := by
  cases v
  · exact (ne rfl).elim
  · exact D.pair_58 a p
  · exact D.pair_76 a p
  · exact D.fork_28 a p
  · exact D.fork_46 a p
  · obtain ⟨_,_,_,_,_,n,x,y,q,b,d⟩ := p
    exact D.twin_fork a x y n q b d
  · obtain ⟨_,_,_,_,_,⟨h,w,n,x,y,b,d,q⟩,e⟩ := p
    exact D.directed_six a h w n x y q b d e PicksA.identity_code Mid3A.checked
      PicksA.site directA sixA_joins
  · obtain ⟨_,_,_,_,_,⟨h,w,n,x,y,b,d,q⟩,e⟩ := p
    exact D.directed_six a h w n x y q b d e PicksB.identity_code Mid3B.checked
      PicksB.site directB sixB_joins
  · obtain ⟨_,_,_,_,_,⟨h,w,n,x,y,b,d,q⟩,e⟩ := p
    exact D.directed_six a h w n x y q b d e PicksC.identity_code Mid3C.checked
      PicksC.site directC sixC_joins
  · obtain ⟨_,_,_,_,_,⟨h,w,n,x,y,b,d,q⟩,e⟩ := p
    exact D.directed_six a h w n x y q b d e PicksD.identity_code Mid3D.checked
      PicksD.site directD sixD_joins
  · obtain ⟨_,_,_,_,_,⟨h,w,n,x,y,b,d,q⟩,e⟩ := p
    exact D.directed_six a h w n x y q b d e PicksE.identity_code Mid3E.checked
      PicksE.site directE sixE_joins

theorem six_multi (a : Optimal D.A 6) (h : Fintype.card D.Area≠1) : Within sixMulti D.A := by
  obtain ⟨v,p⟩ := D.six_kind a
  have ne : v≠.solo := by rintro rfl;exact h p
  exact v.in_multi ne (D.six_multi_kind a v ne p)

end World

def SingleSix : Prop := ∀ D : World, Optimal D.A 6 → Fintype.card D.Area=1 →
  Within (stock bank6) D.A

theorem Grow.six_reduction (s : SingleSix) : Catalogue sixAll 6 4309 := by
  apply sixAll_valid.complete six_different six_length
  intro A a
  obtain ⟨M,m⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
  by_cases h : Fintype.card D.Area=1
  · exact (s D a h).adjoinRight sixMulti
  exact (D.six_multi a h).adjoinLeft SoloStock.family

end Hex.Honey
