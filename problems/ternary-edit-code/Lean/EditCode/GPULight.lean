import EditCode.GPULeafFast
import EditCode.CatalogueData
import EditCode.FourCatalogue

namespace EditCode.GPULight
open CatalogueSearch (Slot Domains Problem)

inductive Descriptor
  | profile (a b c d : Nat)
  | anchor (w : Nat)
deriving DecidableEq, Repr

/-- The checked bridge equates this array with the mathematical job list. -/
def descriptors : Array Descriptor := #[
  .profile 1 5 5 3,
  .profile 1 5 5 4,
  .profile 1 5 5 5,
  .profile 1 5 5 6,
  .profile 1 5 6 3,
  .profile 1 5 6 4,
  .profile 1 5 6 5,
  .profile 1 5 6 6,
  .profile 2 4 4 4,
  .profile 2 4 4 5,
  .profile 2 4 4 6,
  .profile 2 4 5 3,
  .profile 2 4 5 4,
  .profile 2 4 5 5,
  .profile 2 4 5 6,
  .profile 2 4 6 2,
  .profile 2 4 6 3,
  .profile 2 4 6 4,
  .profile 2 4 6 5,
  .profile 2 4 6 6,
  .profile 2 5 5 6,
  .profile 3 3 3 6,
  .profile 3 3 4 5,
  .profile 3 3 4 6,
  .profile 3 3 5 4,
  .profile 3 3 5 5,
  .profile 3 3 5 6,
  .profile 3 3 6 3,
  .profile 3 3 6 4,
  .profile 3 3 6 5,
  .profile 3 3 6 6,
  .profile 3 4 4 6,
  .profile 3 4 5 6,
  .profile 4 2 4 6,
  .profile 4 2 5 5,
  .profile 4 2 5 6,
  .profile 4 2 6 4,
  .profile 4 2 6 5,
  .profile 4 2 6 6,
  .profile 4 3 3 6,
  .profile 4 3 4 6,
  .profile 4 3 5 6,
  .profile 4 4 4 6,
  .profile 5 1 5 6,
  .profile 5 1 6 5,
  .profile 5 1 6 6,
  .profile 5 2 4 6,
  .profile 5 2 5 6,
  .profile 5 3 3 6,
  .profile 5 3 4 6,
  .profile 6 0 6 6,
  .profile 6 1 5 6,
  .profile 6 2 4 6,
  .profile 6 3 3 6,
  .anchor 159,
  .anchor 156,
  .anchor 153,
  .anchor 150,
  .anchor 147,
  .anchor 144,
  .anchor 141,
  .anchor 138,
  .anchor 135,
  .anchor 132,
  .anchor 129,
  .anchor 126,
  .anchor 123,
  .anchor 120,
  .anchor 117,
  .anchor 114,
  .anchor 111,
  .anchor 108,
  .anchor 105,
  .anchor 102,
  .anchor 99,
  .anchor 96,
  .anchor 93,
  .anchor 90,
  .anchor 87,
  .anchor 84,
  .anchor 81,
  .anchor 78,
  .anchor 75,
  .anchor 72,
  .anchor 69,
  .anchor 66,
  .anchor 63,
  .anchor 60,
  .anchor 57,
  .anchor 54,
  .anchor 51,
  .anchor 48,
  .anchor 45,
  .anchor 42,
  .anchor 39,
  .anchor 36,
  .anchor 33,
  .anchor 30,
  .anchor 27,
  .anchor 24,
  .anchor 21,
  .anchor 18,
  .anchor 15,
  .anchor 12,
  .anchor 9,
  .anchor 6,
  .anchor 3,
  .anchor 0,
  .profile 2 5 5 2,
  .profile 2 5 5 3,
  .profile 2 5 5 4,
  .profile 2 5 5 5,
  .profile 3 4 4 4,
  .profile 3 4 4 5,
  .profile 3 4 5 3,
  .profile 3 4 5 4,
  .profile 3 4 5 5,
  .profile 4 3 4 5,
  .profile 4 3 5 4,
  .profile 4 3 5 5,
  .profile 4 4 4 5,
  .profile 5 2 5 5,
  .profile 5 3 4 5]

def quota : Descriptor → CatalogueData.Quota
  | .profile a b c d => fun s =>
    Fin.ofNat 8 ((⟨a,b,c,d⟩ : Corners).matrix (CatalogueData.ends s).1 (CatalogueData.ends s).2)
  | .anchor _ => fun _ => 4

def bank : CatalogueData.Bank := Vector.ofFn fun k =>
  CatalogueData.buildCatalog (FourCatalogue.vertices k.val)

structure Input where
  problem : Problem
  domains : Domains

private def uniformProblem := CatalogueData.problem bank (fun _ => 4)

def setup : Descriptor → Input
  | j@(.profile ..) =>
    let q := quota j
    ⟨CatalogueData.problem bank q,CatalogueData.initial bank q⟩
  | .anchor word =>
    let v := Fin.ofNat 81 (word / 3)
    let initial := CatalogueData.initial bank (fun _ => 4)
    let part := CatalogueData.signature (fun c : List Four.Vertex =>
      c.contains v && c.all (fun w => decide (v ≤ w))) bank[4].entries.toList
    ⟨uniformProblem,initial.set 0 part⟩

private def prepared : Array (Thunk Input) :=
  descriptors.map (fun d => Thunk.mk fun _ => setup d)

def check (i : Nat) (s : Slot) (lo hi : Nat) (bytes : ByteArray) : Bool :=
  match prepared[i]? with
  | none => false
  | some th => GPU.LeafFast.verify th.get.problem th.get.domains s lo hi bytes

theorem check_of_get {i : Nat} {d : Descriptor} (e : descriptors[i]? = some d)
    (s : Slot) (lo hi : Nat) (bytes : ByteArray) :
    check i s lo hi bytes = GPU.verify (setup d).problem (setup d).domains s lo hi bytes := by
  simp [check,prepared,Array.getElem?_map,e,GPU.LeafFast.verify_eq]
  rfl

def sizes : Vector Nat 8 := #v[1,81,1725,11077,19356,8100,918,48]

def limit (i : Nat) (s : Slot) := (descriptors[i]?.map (fun d => sizes[(quota d s).val])).getD 0

end EditCode.GPULight
