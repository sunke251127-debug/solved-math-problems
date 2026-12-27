import AllLengths
import Mounted
import ColumnSum

/-! The two common state tables can be used on other geometries.
The quotient is checked against each actual incidence graph. -/
namespace Hex.Honey.Charge
open Finset Frontier Series

def rename {h n m d : ℕ} (T : QuotientData h n m d) (g v : Fin m → Fin m) :
    QuotientData h n m d :=
  {T with links := ⟨g ∘ T.links.src,g ∘ T.links.dst⟩,
          group := g ∘ T.group, leader := T.leader ∘ v}

def Built (A : Finset Pt) (r n : ℕ) :=
  ∃ P : Patch, P.C=areaOf A ∧ Disk P.C (22+9*r+35*n) ∧ Perfect P ∧
    P.M 0 0 ∧ lineEnd P.C 0 ∧ OpenLaw P r n

def Piece (A : Finset Pt) (o : Pt) :=
  ∃ P : Patch, P.C=areaOf A ∧ Disk P.C 35 ∧ Perfect P ∧ P.M 0 0 ∧
    P.M o o ∧ lineStart P.C 0 ∧ lineEnd P.C o ∧ CycleLaw P o

structure StartData {m : ℕ} (R : Matrix m) (o : Fin m) (L : List Tag) (r : ℕ) : Prop where
  accurate : Accurate R L
  law : R.legal
  ok : ∀ t ∈ L, Tag.checkOne o t
  weight : ∀ {K : Type} [CommSemiring K] (z : K) (i : Mode),
    subtotal L.toFinset (Tag.stop o) i z=openAt (2+r) (seed r z) z i

structure NextData {m : ℕ} (R : Matrix m) (i o : Fin m) (L : List Tag) : Prop where
  accurate : Accurate R L
  law : R.legal
  ok : ∀ t ∈ L, Tag.checkTwo i o t
  weight : ∀ {K : Type} [CommSemiring K] (z : K) (u v : Mode),
    channel L.toFinset (Tag.pass i o) u v z=block z u v

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem data3 : StartData Slice3.mat 1 Slice3.tags 0 :=
  ⟨Slice3.all_tags,Slice3.law,by decide +kernel,fun z i => Slice3.entries z i⟩

theorem data4 : StartData Slice4.mat 1 Slice4.tags 1 :=
  ⟨Slice4.all_tags,Slice4.law,by decide +kernel,fun z i => Slice4.entries z i⟩

theorem data5 : StartData Slice5.mat 1 Slice5.tags 2 :=
  ⟨Slice5.all_tags,Slice5.law,by decide +kernel,fun z i => Slice5.entries z i⟩

theorem data6 : StartData Slice6.mat 1 Slice6.tags 3 :=
  ⟨Slice6.all_tags,Slice6.law,by decide +kernel,fun z i => Slice6.entries z i⟩

theorem data35 : NextData Slice35.mat 3 1 Slice35.tags :=
  ⟨Slice35.all_tags,Slice35.law,by decide +kernel,fun z i j => Slice35.entries z i j⟩

variable {h n m d r : ℕ} {R : Matrix m} {L : List Tag}
  {hop : Fin m → Fin m → Fin d} {i j : Fin m} {Z : List Pt} {o : Pt}

theorem StartData.build (a : StartData R j L r) (T : QuotientData h n m d)
    (len : h=22+9*r) (fit : T.Fit) (arcs : T.links.accounts R hop)
    (cells : T.lists Z) (right : T.Exit 0) (pm : T.pairedAt 0)
    (endId : T.block (B 0)=j) : Built Z.toFinset r 0 := by
  have p := T.toMesh.physical fit.good.valid
  have y := T.toLayout.shell fit.positive fit.shell
  subst h
  refine ⟨T.patch,T.toLayout.exact_cells cells,y,p,pm,Layout.exit_ok right,?_⟩
  subst j
  exact ⟨_,_,_,_,a.accurate.initial fit.good arcs a.law (black (p.adjacent _ _ pm)) a.ok,
    fun z i => a.weight z i⟩

theorem NextData.build (a : NextData R i j L) (T : QuotientData 35 n m d)
    (fit : T.Fit) (arcs : T.links.accounts R hop)
    (cells : T.lists Z) (left : T.entrance) (right : T.Exit o)
    (pm : T.pairedAt 0) (out : T.pairedAt o)
    (startId : T.block (B 0)=i) (endId : T.block (B o)=j) : Piece Z.toFinset o := by
  have p := T.toMesh.physical fit.good.valid
  refine ⟨T.patch,T.toLayout.exact_cells cells,T.toLayout.shell fit.positive fit.shell,
    p,pm,out,T.first_port left,Layout.exit_ok right,?_⟩
  subst i j
  exact ⟨_,_,_,_,a.accurate.extension fit.good arcs a.law (black (p.adjacent _ _ pm))
    (black (p.adjacent _ _ out)) a.ok,fun z u v => a.weight z u v⟩

end Hex.Honey.Charge
