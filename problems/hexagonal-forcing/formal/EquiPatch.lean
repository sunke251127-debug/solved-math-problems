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

/- Keep each reduction small even in a process with the complete
construction imported. Each list is split by an identity in Lean. -/
private theorem segment (n : ℕ) {P : Tag → Prop} {L : List Tag}
    (a : ∀ t ∈ L.take n, P t) (b : ∀ t ∈ L.drop n, P t) : ∀ t ∈ L, P t := by
  intro t h
  have g : t ∈ L.take n ++ L.drop n := by rwa [List.take_append_drop]
  exact (List.mem_append.mp g).elim (a t) (b t)

private theorem fee5at0 : ∀ t ∈ (Slice5.tags.drop 0).take 128,
    Tag.checkOne (1:Fin 17) t := by decide +kernel
private theorem fee5at128 : ∀ t ∈ (Slice5.tags.drop 128).take 128,
    Tag.checkOne (1:Fin 17) t := by decide +kernel

private theorem fee5 : ∀ t ∈ Slice5.tags, Tag.checkOne (1:Fin 17) t := by
  refine segment 128 fee5at0 ?_
  refine segment 128 fee5at128 ?_
  decide +kernel

private theorem fee6at0 : ∀ t ∈ (Slice6.tags.drop 0).take 128,
    Tag.checkOne (1:Fin 19) t := by decide +kernel
private theorem fee6at128 : ∀ t ∈ (Slice6.tags.drop 128).take 128,
    Tag.checkOne (1:Fin 19) t := by decide +kernel
private theorem fee6at256 : ∀ t ∈ (Slice6.tags.drop 256).take 128,
    Tag.checkOne (1:Fin 19) t := by decide +kernel
private theorem fee6at384 : ∀ t ∈ (Slice6.tags.drop 384).take 128,
    Tag.checkOne (1:Fin 19) t := by decide +kernel

private theorem fee6 : ∀ t ∈ Slice6.tags, Tag.checkOne (1:Fin 19) t := by
  refine segment 128 fee6at0 ?_
  refine segment 128 fee6at128 ?_
  refine segment 128 fee6at256 ?_
  refine segment 128 fee6at384 ?_
  decide +kernel

private theorem fee35at0 : ∀ t ∈ (Slice35.tags.drop 0).take 96,
    Tag.checkTwo (3:Fin 20) 1 t := by decide +kernel
private theorem fee35at96 : ∀ t ∈ (Slice35.tags.drop 96).take 96,
    Tag.checkTwo (3:Fin 20) 1 t := by decide +kernel
private theorem fee35at192 : ∀ t ∈ (Slice35.tags.drop 192).take 96,
    Tag.checkTwo (3:Fin 20) 1 t := by decide +kernel
private theorem fee35at288 : ∀ t ∈ (Slice35.tags.drop 288).take 96,
    Tag.checkTwo (3:Fin 20) 1 t := by decide +kernel
private theorem fee35at384 : ∀ t ∈ (Slice35.tags.drop 384).take 96,
    Tag.checkTwo (3:Fin 20) 1 t := by decide +kernel
private theorem fee35at480 : ∀ t ∈ (Slice35.tags.drop 480).take 96,
    Tag.checkTwo (3:Fin 20) 1 t := by decide +kernel

private theorem fee35 : ∀ t ∈ Slice35.tags, Tag.checkTwo (3:Fin 20) 1 t := by
  refine segment 96 fee35at0 ?_
  refine segment 96 fee35at96 ?_
  refine segment 96 fee35at192 ?_
  refine segment 96 fee35at288 ?_
  refine segment 96 fee35at384 ?_
  refine segment 96 fee35at480 ?_
  decide +kernel

theorem data3 : StartData Slice3.mat 1 Slice3.tags 0 :=
  ⟨Slice3.all_tags,Slice3.law,by decide +kernel,fun z i => Slice3.entries z i⟩

theorem data4 : StartData Slice4.mat 1 Slice4.tags 1 :=
  ⟨Slice4.all_tags,Slice4.law,by decide +kernel,fun z i => Slice4.entries z i⟩

theorem data5 : StartData Slice5.mat 1 Slice5.tags 2 :=
  ⟨Slice5.all_tags,Slice5.law,fee5,fun z i => Slice5.entries z i⟩

theorem data6 : StartData Slice6.mat 1 Slice6.tags 3 :=
  ⟨Slice6.all_tags,Slice6.law,fee6,fun z i => Slice6.entries z i⟩

theorem data35 : NextData Slice35.mat 3 1 Slice35.tags :=
  ⟨Slice35.all_tags,Slice35.law,fee35,fun z i j => Slice35.entries z i j⟩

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
