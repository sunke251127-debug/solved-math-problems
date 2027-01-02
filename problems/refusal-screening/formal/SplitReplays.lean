import SplitBatch01
import SplitBatch02
import SplitBatch03
import SplitBatch04
import SplitBatch05
import SplitBatch06
import SplitBatch07
import SplitBatch08
import SplitBatch09
import SplitBatch10
import SplitBatch11
import SplitBatch12
import SplitBatch13
import SplitBatch14
import SplitBatch15
import SplitBatch16
import SplitBatch17
import SplitBatch18
import SplitBatch19
import SplitBatch20
import SplitBatch21

/-! Assembly of the twelve integer regions. -/
namespace Screening.Split.Packet

theorem checked10 : Passed (test .one false) :=
  b10_1

theorem checked11 : Passed (test .one true) :=
  (split_at .a b11_1 (split_at .a b11_2 (split_at .c b11_3 (split_at .c b11_4 (split_at .c b11_5
    (split_at .d b11_6 b11_7))))))

theorem checked20 : Passed (test .two false) :=
  (split_at .a b20_1 (split_at .a b20_2 b20_3))

theorem checked21 : Passed (test .two true) :=
  (split_at .a b21_1 (split_at .a b21_2 (split_at .c b21_3 (split_at .c b21_4 (split_at .c b21_5
    (split_at .c b21_6 (split_at .d b21_7 (split_at .d b21_8 b21_9))))))))

theorem checked30 : Passed (test .three false) :=
  (split_at .a b30_1 b30_2)

theorem checked31 : Passed (test .three true) :=
  (split_at .a b31_1 (split_at .a b31_2 (split_at .c b31_3 (split_at .c b31_4 (split_at .c b31_5
    (split_at .c b31_6 (split_at .d b31_7 (split_at .d b31_8 b31_9))))))))

theorem checked40 : Passed (test .four false) :=
  (split_at .a b40_1 (split_at .a b40_2 (split_at .c b40_3 (split_at .c b40_4 b40_5))))

theorem checked41 : Passed (test .four true) :=
  (split_at .a b41_1 (split_at .a b41_2 (split_at .c b41_3 (split_at .c b41_4 (split_at .c b41_5
    (split_at .c b41_6 (split_at .c b41_7 (split_at .d b41_8 (split_at .d b41_9 (split_at .d
    b41_10 (split_at .d b41_11 b41_12)))))))))))

theorem checked50 : Passed (test .odd false) :=
  (split_at .a b50_1 (split_at .a b50_2 (ordered .c .e true (by decide) (ordered .d .c true
    (by decide) b50_3 b50_4) (split_at .c b50_5 (split_at .c b50_6 (split_at .c b50_7 (split_at .c
    b50_8 (ordered .d .e true (by decide) b50_9 b50_10))))))))

theorem checked51 : Passed (test .odd true) :=
  (split_at .a (split_at .a b51_1 (split_at .a b51_2 (ordered .b .e true (by decide) (ordered .d .e
    true (by decide) (ordered .c .b true (by decide) b51_3 b51_4) b51_5) (split_at .b b51_6
    b51_7)))) (split_at .a (split_at .a b51_8 (ordered .b .e true (by decide) (ordered .d .e true
    (by decide) (ordered .c .b true (by decide) b51_9 (ordered .c .e true (by decide) b51_10
    b51_11)) b51_12) (split_at .b b51_13 (split_at .b b51_14 b51_15)))) (ordered .c .f true
    (by decide) (ordered .e .f true (by decide) (ordered .d .c true (by decide) (ordered .c .a
    true (by decide) (ordered .d .a true (by decide) b51_16 b51_17) (split_at .c b51_18 (split_at
    .c b51_19 (ordered .d .a true (by decide) b51_20 b51_21)))) (ordered .d .f true (by decide)
    (ordered .c .a true (by decide) (ordered .d .a true (by decide) b51_22 b51_23) (split_at .c
    b51_24 b51_25)) (split_at .d b51_26 (split_at .d b51_27 (split_at .d b51_28 (ordered .a .c
    true (by decide) b51_29 (ordered .a .d true (by decide) b51_30 b51_31))))))) (split_at .e
    (ordered .d .c true (by decide) b51_32 b51_33) (split_at .e b51_34 (split_at .e b51_35
    (split_at .e b51_36 (ordered .c .d true (by decide) (ordered .a .c true (by decide) b51_37
    (ordered .a .e true (by decide) b51_38 (ordered .a .f true (by decide) b51_39 (ordered .a .d
    false (by decide) (split_at .d b51_40 (ordered .b .d false (by decide) (ordered .a .d false
    (by decide) b51_41 b51_42) b51_43)) b51_44)))) (ordered .e .c true (by decide) b51_45
    b51_46))))))) (split_at .c (split_at .d b51_47 (split_at .d b51_48 (split_at .d b51_49
    (split_at .d b51_50 (ordered .c .e true (by decide) b51_51 b51_52))))) (split_at .c (split_at
    .d b51_53 (split_at .d b51_54 (split_at .d b51_55 (ordered .c .e true (by decide) b51_56
    b51_57)))) (split_at .c (split_at .d b51_58 (split_at .d b51_59 (ordered .c .e true
    (by decide) b51_60 b51_61))) (split_at .c (split_at .d b51_62 (ordered .c .e true (by decide)
    b51_63 (split_at .c b51_64 b51_65))) (ordered .d .f true (by decide) (ordered .e .f true
    (by decide) b51_66 (split_at .e b51_67 (split_at .e b51_68 (split_at .e b51_69 (split_at .e
    b51_70 b51_71))))) (split_at .d b51_72 (split_at .d b51_73 (split_at .d b51_74 (split_at .d
    b51_75 (ordered .a .c true (by decide) b51_76 (ordered .a .e true (by decide) b51_77 (ordered
    .a .f true (by decide) b51_78 (ordered .d .a true (by decide) b51_79 b51_80))))))))))))))))

theorem checked60 : Passed (test .even false) :=
  (split_at .a b60_1 (split_at .a b60_2 (ordered .c .e true (by decide) (ordered .d .c true
    (by decide) b60_3 b60_4) (split_at .c b60_5 (split_at .c b60_6 (split_at .c b60_7 (split_at .c
    b60_8 (ordered .d .e true (by decide) b60_9 b60_10))))))))

theorem checked61 : Passed (test .even true) :=
  (split_at .a (split_at .a b61_1 (split_at .a b61_2 (ordered .b .e true (by decide) (ordered .d .e
    true (by decide) (ordered .c .b true (by decide) b61_3 b61_4) b61_5) (split_at .b b61_6
    b61_7)))) (split_at .a (split_at .a b61_8 (ordered .b .e true (by decide) (ordered .d .e true
    (by decide) (ordered .c .b true (by decide) b61_9 (ordered .c .e true (by decide) b61_10
    b61_11)) b61_12) (split_at .b b61_13 (split_at .b b61_14 b61_15)))) (ordered .c .f true
    (by decide) (ordered .e .f true (by decide) (ordered .d .c true (by decide) (ordered .c .a
    true (by decide) (ordered .d .a true (by decide) b61_16 b61_17) (split_at .c b61_18 (split_at
    .c b61_19 (ordered .d .a true (by decide) b61_20 b61_21)))) (ordered .d .f true (by decide)
    (ordered .c .a true (by decide) (ordered .d .a true (by decide) b61_22 b61_23) b61_24)
    (split_at .d b61_25 (split_at .d b61_26 (split_at .d b61_27 (ordered .a .c true (by decide)
    b61_28 (ordered .a .d true (by decide) b61_29 b61_30))))))) (split_at .e (ordered .d .c true
    (by decide) b61_31 b61_32) (split_at .e b61_33 (split_at .e b61_34 (split_at .e b61_35
    (ordered .c .d true (by decide) (ordered .a .c true (by decide) b61_36 (ordered .a .e true
    (by decide) b61_37 (ordered .a .f true (by decide) b61_38 (ordered .a .d false (by decide)
    (split_at .d b61_39 (ordered .b .d false (by decide) (ordered .a .d false (by decide) b61_40
    b61_41) b61_42)) b61_43)))) (ordered .e .c true (by decide) b61_44 b61_45))))))) (split_at .c
    (split_at .d b61_46 (split_at .d b61_47 (split_at .d b61_48 (split_at .d b61_49 (ordered .c .e
    true (by decide) b61_50 b61_51))))) (split_at .c (split_at .d b61_52 (split_at .d b61_53
    (split_at .d b61_54 (ordered .c .e true (by decide) b61_55 b61_56)))) (split_at .c (split_at
    .d b61_57 (split_at .d b61_58 (ordered .c .e true (by decide) b61_59 b61_60))) (split_at .c
    (split_at .d b61_61 (ordered .c .e true (by decide) b61_62 (split_at .c b61_63 b61_64)))
    (ordered .d .f true (by decide) (ordered .e .f true (by decide) b61_65 (split_at .e b61_66
    (split_at .e b61_67 (split_at .e b61_68 (split_at .e b61_69 b61_70))))) (split_at .d b61_71
    (split_at .d b61_72 (split_at .d b61_73 (split_at .d b61_74 (ordered .a .c true (by decide)
    b61_75 (ordered .a .e true (by decide) b61_76 (ordered .a .f true (by decide) b61_77 (ordered
    .d .a true (by decide) (ordered .a .f true (by decide) b61_78 (ordered .a .d true (by decide)
    (ordered .a .b true (by decide) b61_79 b61_80) b61_81)) b61_82))))))))))))))))

end Screening.Split.Packet
