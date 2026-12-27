import PlateGroup
import Marks63B
import Marks63C
import Marks54B
import Marks54C

/-! The four geometric families at order 10. -/
namespace Hex.Honey.Grow
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000

def group63 := Case63B.family++Case63C.family
def codes63 := Marks63B.keys++Marks63C.keys

theorem group63_ok : PlateGroup 10 215040 732 addJ12 addJ6 group63 codes63 :=
  plate_group Marks63B.test Marks63C.test Case63B.volume Case63C.volume
    (by decide +kernel) Case63B.cover Case63C.cover

theorem group63_sizes : Case63B.family.length=433 ∧ Case63C.family.length=299 ∧
    group63.length=732 := by
  have len1 := congrArg List.length Marks63B.test.key
  have len2 := congrArg List.length Marks63C.test.key
  rw [List.length_map] at len1 len2
  rw [group63,List.length_append,len1,len2]
  decide +kernel

def group54 := Case54B.family++Case54C.family
def codes54 := Marks54B.keys++Marks54C.keys

theorem group54_ok : PlateGroup 10 215040 696 addJ10 addJ8 group54 codes54 :=
  plate_group Marks54B.test Marks54C.test Case54B.volume Case54C.volume
    (by decide +kernel) Case54B.cover Case54C.cover

theorem group54_sizes : Case54B.family.length=410 ∧ Case54C.family.length=286 ∧
    group54.length=696 := by
  have len1 := congrArg List.length Marks54B.test.key
  have len2 := congrArg List.length Marks54C.test.key
  rw [List.length_map] at len1 len2
  rw [group54,List.length_append,len1,len2]
  decide +kernel

def wingSet10 := group63++group54

private theorem positives :
    ((codes63++codes54).filter (digit 22)).Nodup := by
  apply sparse_keys 22
  decide +kernel

private theorem negatives :
    ((codes63++codes54).filter fun x => !digit 22 x).Nodup := by
  apply sparse_keys 22
  decide +kernel

theorem unique10 : (codes63++codes54).Nodup :=
  nodup_sides (p:=digit 22) positives negatives

end Hex.Honey.Grow
