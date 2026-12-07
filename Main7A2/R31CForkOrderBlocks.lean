import Main7A2.R31CForkOrderGeneric
namespace Main7A2.ForkOrbit
set_option maxRecDepth 10000
set_option maxHeartbeats 200000
theorem inc_0 : IncreasingFrom 0 rows0 :=
  increasingBool_sound rows0 0 (by decide)

theorem inc_1 : IncreasingFrom 123545 rows1 :=
  increasingBool_sound rows1 123545 (by decide)

theorem inc_2 : IncreasingFrom 151757 rows2 :=
  increasingBool_sound rows2 151757 (by decide)

theorem inc_3 : IncreasingFrom 158540 rows3 :=
  increasingBool_sound rows3 158540 (by decide)

theorem inc_4 : IncreasingFrom 158939 rows4 :=
  increasingBool_sound rows4 158939 (by decide)

theorem inc_5 : IncreasingFrom 159692 rows5 :=
  increasingBool_sound rows5 159692 (by decide)

theorem inc_6 : IncreasingFrom 159936 rows6 :=
  increasingBool_sound rows6 159936 (by decide)


end Main7A2.ForkOrbit
