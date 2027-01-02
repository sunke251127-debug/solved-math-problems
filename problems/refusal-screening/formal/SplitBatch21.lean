import SplitMarks

/-! Kernel checks for successive subtrees. See SplitReplays for the complete partition. -/
namespace Screening.Split.Packet

open Marks
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem b61_81 : Passed (side (side (side (side (side (side (high (high (high (high (side (high (high (high (high (side (high (high (test .even true) .a) .a) .c .f true) .c) .c) .c) .c) .d .f true) .d) .d) .d) .d) .a .c true) .a .e true) .a .f true) .a .d false) .a .f true) .a .d true) :=
  ⟨(e .a .c (s .a (s .c o o) (s .a o o)) o), by decide +kernel⟩

theorem b61_82 : Passed (side (side (side (side (high (high (high (high (side (high (high (high (high (side (high (high (test .even true) .a) .a) .c .f true) .c) .c) .c) .c) .d .f true) .d) .d) .d) .d) .a .c true) .a .e true) .a .f true) .d .a true) :=
  ⟨(e .b .d (e .c .d (e .b .e o o) (e .b .e o o)) (e .b .e (e .d .e o o) o)), by decide +kernel⟩

end Screening.Split.Packet
