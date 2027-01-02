import SplitMarks

/-! Kernel checks for successive subtrees. See SplitReplays for the complete partition. -/
namespace Screening.Split.Packet

open Marks
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem b41_2 : Passed (low (high (test .four true) .a) .a) :=
  ⟨(s .a k (s .b (s .c (s .b o (s .b o (s .b o (s .b o (s .b o o))))) (s .c (s .b o (s .b o (s .b o
    (s .b o o)))) (s .c (s .b o (s .b o (s .b o o))) (s .c (s .b o (s .b o o)) (s .c (s .b o o)
    o))))) (s .b (s .c (s .b o (s .b o (s .b o (s .b o (s .b o o))))) (s .c (s .b o (s .b o (s .b
    o (s .b o o)))) (s .c (s .b o (s .b o (s .b o o))) (s .c (s .b o (s .b o o)) (s .b (s .b o o)
    o))))) (s .b (s .c (s .b o (s .b o (s .b o (s .b o (s .b o o))))) (s .c (s .b o (s .b o (s .b
    o (s .b o o)))) (s .c (s .b o (s .b o (s .b o o))) (s .b (s .b o (s .b o o)) (s .b (s .b o o)
    o))))) (s .b (s .c (s .b o (s .b o (s .b o (s .b o (s .b o o))))) (s .c (s .b o (s .b o (s .b
    o (s .b o o)))) (s .b (s .b o (s .b o (s .b o o))) (s .b (s .b o (s .b o o)) (s .b (s .b o o)
    o))))) (s .b (s .c (s .b o (s .b o (s .b o (s .b o (s .b o o))))) (s .b (s .b o (s .b o (s .b
    o (s .b o o)))) (s .b (s .b o (s .b o (s .b o o))) (s .b (s .b o (s .b o o)) (s .b (s .b o o)
    o))))) (s .c (s .c o (s .c o (s .c o (s .c o (s .c o o))))) (s .c (s .c o (s .c o (s .c o (s
    .c o o)))) (s .c (s .c o (s .c o (s .c o o))) (s .c (s .c o (s .c o o)) (s .c (s .c o o)
    o))))))))))), by decide +kernel⟩

theorem b41_3 : Passed (low (high (high (test .four true) .a) .a) .c) :=
  ⟨(s .d (s .c o (s .c o (s .c o (s .c o (s .c o (e .a .c (e .b .c o o) (s .a o o))))))) (s .d (s .c
    o (s .c o (s .c o (s .c o (e .a .c (e .b .c o (s .b o o)) (s .b (s .a o o) o)))))) (s .d (s .c
    o (s .c o (s .c o (e .a .c (e .b .c (s .b o o) (s .b (s .b o o) o)) (s .b (s .a o o) o))))) (s
    .d (s .c o (s .c o (e .a .c (e .b .c (s .b o o) (s .b (s .b o o) (s .c (s .b o o) o))) (s .b
    (s .a o o) (s .b o o))))) (s .d (s .c o (e .a .c (e .b .c (s .b o (s .b o o)) (s .b (s .b o (s
    .b o o)) (s .c (s .b o o) (s .b o o)))) (s .b (s .a o o) (s .b o o)))) (e .a .c (e .b .c (s .b
    o (s .b o o)) (s .b (s .b o (s .b o o)) (e .b .d (s .c o (s .c o o)) (s .b (s .b o (s .b o o))
    (s .b (s .b o o) (s .c o o)))))) (e .a .d (e .b .d o (e .a .b (s .b o (s .b o (s .b o o))) o))
    (e .b .d (s .a o o) (s .b (s .a o o) (s .b o (s .b o o))))))))))), by decide +kernel⟩

theorem b41_4 : Passed (low (high (high (high (test .four true) .a) .a) .c) .c) :=
  ⟨(s .d (s .c o (s .c o (s .c o (s .c o (s .c o (e .a .c (e .b .c o o) (s .a o (s .a o o)))))))) (s
    .d (s .c o (s .c o (s .c o (s .c o (e .a .c (e .b .c o (s .b o o)) (s .a (s .a o o) (s .a o
    o))))))) (s .d (s .c o (s .c o (s .c o (e .a .c (e .b .c o (s .b o o)) (s .a (s .a o o) (s .a
    (s .a o o) o)))))) (s .d (s .c o (s .c o (e .a .c (e .b .c (s .b o o) (s .b (s .b o o) (s .b o
    o))) (s .a (s .a o (s .a o o)) (s .b (s .a o o) (s .a o o)))))) (s .c (s .c o (e .a .c o (s .a
    o o))) (e .a .c (e .b .c (s .b o o) (e .b .d (s .c o o) (s .b (s .b o o) (s .b (s .b o o)
    o)))) (e .a .d (e .b .d o (e .a .b (s .b o (s .b o o)) o)) (s .b (s .a o (s .a o o)) (s .b (s
    .a o (s .a o o)) (e .b .d (s .a o o) (s .a o o))))))))))), by decide +kernel⟩

theorem b41_5 : Passed (low (high (high (high (high (test .four true) .a) .a) .c) .c) .c) :=
  ⟨(s .d (s .c o (s .c o (s .c o (s .c o (s .c (s .a o o) (e .a .c (e .b .c o o) (s .a o (s .a o (s
    .a o (s .a o o)))))))))) (s .d (s .c o (s .c o (s .c o (s .c (s .a o o) (e .a .c (e .b .c o (s
    .b o o)) (s .a (s .a o o) (s .a o (s .a o (s .a o o))))))))) (s .d (s .c o (s .c o (s .c o (e
    .a .c (e .b .c o (s .b o o)) (s .a (s .a o o) (s .a (s .a o o) (s .a o (s .a o o)))))))) (s .c
    (s .c o (s .c (s .a o o) (e .a .c o (s .a o (s .a o o))))) (s .c (s .c o (e .a .c o (e .a .b o
    o))) (c .a .d o (s .a o (e .a .c (e .b .c (s .b (s .b o o) (e .b .d o o)) (e .b .d (e .c .d o
    (s .c o o)) (s .c (s .b o o) o))) (e .b .d (s .a o (s .a o o)) (s .a (s .a o o) (s .a o
    o))))))))))), by decide +kernel⟩

theorem b41_6 : Passed (low (high (high (high (high (high (test .four true) .a) .a) .c) .c) .c) .c) :=
  ⟨(s .d (s .c o (s .c o (s .c o (s .c (s .a o o) (s .c (s .a o (s .a o o)) (c .a .c (e .b .c o o) (s
    .a o (s .a o (s .a o (s .a o o)))))))))) (s .d (s .c o (s .c o (s .c (s .a o o) (s .c (s .a o
    (s .a o o)) (c .a .c (e .b .c o (s .b o o)) (s .a o (s .a o (s .a o (s .a o o))))))))) (s .c
    (s .c o (s .c (s .a o o) (s .c (s .a o (s .a o o)) (e .a .c o (s .a o (s .a o (s .a o o)))))))
    (s .c (s .c (e .a .b o o) (s .c (s .a o (e .a .b o o)) (e .a .c o (s .a o (e .a .b o o))))) (s
    .c (s .c (s .a o o) (s .a o (e .a .c o (e .a .b o o)))) (c .a .d o (s .a o (s .a (e .a .b o o)
    (c .c .a (c .a .d (e .b .d o o) (s .a o o)) (e .b .c (e .b .d o o) (e .b .d (e .c .d o o)
    o))))))))))), by decide +kernel⟩

theorem b41_7 : Passed (low (high (high (high (high (high (high (test .four true) .a) .a) .c) .c) .c) .c) .c) :=
  ⟨(s .d (s .c o (s .c o (s .c (s .a o o) (s .c (s .a o (s .a o o)) (s .c (s .a o (s .a o (s .a o
    o))) (c .a .c (e .b .c o o) (s .a o (s .a o (s .a o (s .a o (s .a o o))))))))))) (s .c (s .c
    (s .a o o) (s .c (s .a o o) (s .c (s .a o (s .a o o)) (s .c (s .a o (s .a o (s .a o o))) (e .a
    .c o (s .a o (s .a o (s .a o (s .a o o))))))))) (s .c (s .c (s .a o o) (s .c (s .a o (e .a .b
    o o)) (s .c (s .a o (s .a o (e .a .b o o))) (e .a .c o (s .a o (s .a o (e .a .b o o))))))) (s
    .c (s .c (s .a o (s .a o o)) (s .c (s .a o (s .a o o)) (s .a o (e .a .c o (s .a o (e .a .b o
    o)))))) (s .c (s .c (s .a o (s .a o (s .a o o))) (s .a o (s .a o (e .a .c o (s .a o o))))) (c
    .a .d o (s .a o (s .a (e .a .b o o) (c .c .a (c .a .c (c .a .d (e .b .d o o) (s .a o (s .a o
    o))) o) (e .b .c (e .b .d o o) (e .b .d (e .c .d o o) o))))))))))), by decide +kernel⟩

theorem b41_8 : Passed (low (high (high (high (high (high (high (high (test .four true) .a) .a) .c) .c) .c) .c) .c) .d) :=
  ⟨(s .d (e .a .c o (s .a o o)) (s .d (e .a .c o (s .a o (s .a o o))) (s .d (e .a .c o (s .a o (s .a
    o (s .a o o)))) (s .d (c .a .c o (s .a o (s .a o (s .a o o)))) (s .d (c .a .c o (s .a o (s .a
    o (s .a o (s .a o o))))) (c .a .c o (s .a o (e .a .d o (s .a o (s .a o (s .a o (s .a o
    o)))))))))))), by decide +kernel⟩

theorem b41_9 : Passed (low (high (high (high (high (high (high (high (high (test .four true) .a) .a) .c) .c) .c) .c) .c) .d) .d) :=
  ⟨(s .d (e .a .c o (s .a o (s .a o o))) (s .d (e .a .c o (s .a o (s .a o (s .a o o)))) (s .d (c .a
    .c o (s .a o (s .a o (s .a o o)))) (s .d (s .a o (e .a .c o (s .a o (s .a o (s .a o (s .a o
    o)))))) (c .a .c o (s .a o (e .a .d o (s .a o (s .a o (s .a o (s .a o o))))))))))), by decide +kernel⟩

theorem b41_10 : Passed (low (high (high (high (high (high (high (high (high (high (test .four true) .a) .a) .c) .c) .c) .c) .c) .d) .d) .d) :=
  ⟨(s .d (e .a .c o (s .a o (s .a o (s .a o (s .a o o))))) (s .d (c .a .c o (s .a o (s .a o (s .a o
    (s .a o o))))) (s .d (c .a .c o (s .a o (s .a o (e .a .c (s .a o (s .a o (s .a o o))) o)))) (c
    .a .c o (s .a o (e .a .d o (s .a o (e .a .c (s .a o (s .a o (s .a o (s .a o o)))) (e .a .b o
    o))))))))), by decide +kernel⟩

theorem b41_11 : Passed (low (high (high (high (high (high (high (high (high (high (high (test .four true) .a) .a) .c) .c) .c) .c) .c) .d) .d) .d) .d) :=
  ⟨(s .d (c .a .c o (s .a o (s .a o (s .a o (s .a o o))))) (s .d (c .a .c o (s .a o (s .a o (s .a o
    (s .a o (s .a o o)))))) (c .a .c o (e .a .d o (s .a o (s .a o (s .a o (e .a .c (s .a o (s .a o
    (s .a o o))) o)))))))), by decide +kernel⟩

end Screening.Split.Packet
