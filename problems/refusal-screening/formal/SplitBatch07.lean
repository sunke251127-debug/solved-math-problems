import SplitMarks

/-! Kernel checks for successive subtrees. See SplitReplays for the complete partition. -/
namespace Screening.Split.Packet

open Marks
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem b51_12 : Passed (side (side (high (low (high (test .odd true) .a) .a) .a) .e .b false) .d .e true) :=
  ⟨(s .d (c .c .b (s .b (s .b (s .b o o) (s .b o o)) (s .b (s .b (s .b o o) (s .b o o)) (s .c (s .b
    (s .b o o) (s .c o o)) (s .c o o)))) (s .c (s .b (e .a .b o o) o) (s .c (e .a .c o o) (s .c (e
    .a .c o o) o)))) (s .d (c .c .b (s .b (s .b o o) (s .c (s .b o o) o)) (s .c (s .b o o) (s .c o
    o))) (s .d (c .c .b (s .c (s .b o (s .b o o)) o) (s .c o o)) (s .d (c .c .b (s .c (s .b o o)
    o) o) (c .b .c o (c .d .b o o)))))), by decide +kernel⟩

theorem b51_13 : Passed (low (side (high (low (high (test .odd true) .a) .a) .a) .b .e true) .b) :=
  ⟨(s .c (c .b .c (s .b (s .b o (s .b o (s .b o o))) (s .b o (s .b o o))) (s .b (s .b o (s .b o o))
    (s .b (s .b o o) (s .b o (s .b o o))))) (s .c (c .b .c (s .c (s .b o o) (s .b o o)) (s .b o (s
    .b o (s .b o o)))) (s .c (c .b .c (s .b (s .b o o) o) (s .b o (s .b o o))) (s .c (c .b .c o (s
    .b o o)) (c .b .d (c .c .d o o) o))))), by decide +kernel⟩

theorem b51_14 : Passed (low (high (side (high (low (high (test .odd true) .a) .a) .a) .b .e true) .b) .b) :=
  ⟨(s .c (c .b .c (s .b (s .b o o) (s .b o o)) (s .b (s .b o o) (s .b o (s .b o (s .b o o))))) (s .c
    (c .b .c o (s .b o (s .b o (s .b o o)))) (s .c (c .b .c o (s .b o (s .b o o))) (c .b .d (c .c
    .d o (s .c o o)) (s .b (s .b o o) o))))), by decide +kernel⟩

theorem b51_15 : Passed (high (high (side (high (low (high (test .odd true) .a) .a) .a) .b .e true) .b) .b) :=
  ⟨(s .b (s .c (c .b .c o (s .b o (s .b o (s .b o (s .b o o))))) (s .c (c .b .c o (s .b o (s .b o (s
    .b o o)))) (c .b .d (c .c .d o (s .c o (s .c o o))) (s .b (s .b o (s .b o o)) (s .b (s .b o o)
    o))))) (s .b (s .c (c .b .c o (s .b o (s .b o (s .b o (s .b o o))))) (c .b .d (c .c .d o (s .c
    o (s .c o (s .c o o)))) (s .b (s .b o (s .b o (s .b o o))) (s .b (s .b o (s .b o o)) (s .b (s
    .b o o) o))))) (c .c .e (c .d .e o (s .d o (s .d o (s .d o (s .d o o))))) (s .c (s .c o (s .c
    o (s .c o (s .c o o)))) (s .c (s .c o (s .c o (s .c o o))) (s .c (s .c o (s .c o o)) (s .c (s
    .c o o) o))))))), by decide +kernel⟩

theorem b51_16 : Passed (side (side (side (side (side (high (high (test .odd true) .a) .a) .f .c false) .f .e false) .c .d false) .a .c false) .a .d false) :=
  ⟨(c .e .f (e .a .d o o) (c .e .a (e .a .d o o) (s .e o o))), by decide +kernel⟩

theorem b51_17 : Passed (side (side (side (side (side (high (high (test .odd true) .a) .a) .f .c false) .f .e false) .c .d false) .a .c false) .d .a true) :=
  ⟨(s .d (e .d .e o (s .d o (s .d o o))) (e .e .f (e .d .f o (s .d o (s .d o (s .d o o)))) (s .d (s
    .d o o) (s .d o (s .d o o))))), by decide +kernel⟩

theorem b51_18 : Passed (low (side (side (side (side (high (high (test .odd true) .a) .a) .f .c false) .f .e false) .c .d false) .c .a true) .c) :=
  ⟨(s .c (e .c .d o (s .c o (s .c o (s .c o o)))) (s .c (e .c .d o (s .c o (s .c o o))) (c .c .a (e
    .d .e o (s .d o o)) (e .d .e (e .c .e o (s .c o (s .c o o))) (s .c o (s .c o o)))))), by decide +kernel⟩

theorem b51_19 : Passed (low (high (side (side (side (side (high (high (test .odd true) .a) .a) .f .c false) .f .e false) .c .d false) .c .a true) .c) .c) :=
  ⟨(s .c (e .c .d o (s .c o (s .c o (s .c o o)))) (c .c .a (e .d .e o (s .d o (s .d o o))) (e .d .e
    (e .c .e o (s .c o (s .c o (s .c o o)))) (s .c (s .c o o) (s .c o (s .c o o)))))), by decide +kernel⟩

theorem b51_20 : Passed (side (high (high (side (side (side (side (high (high (test .odd true) .a) .a) .f .c false) .f .e false) .c .d false) .c .a true) .c) .c) .a .d false) :=
  ⟨(e .e .f (s .c o (e .c .f o (s .c o (s .c o o)))) (s .e (s .c o (s .c o (s .c o o))) (s .e (s .c o
    (s .c o o)) (s .e (s .c o o) o)))), by decide +kernel⟩

theorem b51_21 : Passed (side (high (high (side (side (side (side (high (high (test .odd true) .a) .a) .f .c false) .f .e false) .c .d false) .c .a true) .c) .c) .d .a true) :=
  ⟨(s .d (e .d .e (e .c .e o o) (s .d o (s .d o o))) (e .e .f (e .d .f (e .c .f o o) (s .d o (s .d o
    (s .d o o)))) (s .d (s .d o o) (s .d o (s .d o o))))), by decide +kernel⟩

theorem b51_22 : Passed (side (side (side (side (side (side (high (high (test .odd true) .a) .a) .f .c false) .f .e false) .d .c true) .f .d false) .a .c false) .a .d false) :=
  ⟨(e .e .f (e .a .c o o) (s .e (e .a .c o o) (s .e (e .a .c o o) (e .b .e (e .a .c o o) (e .a .c o
    o))))), by decide +kernel⟩

end Screening.Split.Packet
