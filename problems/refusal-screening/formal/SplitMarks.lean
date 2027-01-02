import SplitPortions

/-! Notation for binary subdivisions and their leaves. -/
namespace Screening.Split.Packet.Marks

open Tree

def o := tip .ordinary
def k := tip .small
def z := tip .exact
def w := tip .wide
def s := shift
def c (i j : Ix) := order i j true
def e (i j : Ix) := order i j false

end Screening.Split.Packet.Marks
