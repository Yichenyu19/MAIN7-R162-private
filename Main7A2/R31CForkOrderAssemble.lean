import Main7A2.R31CForkOrderBlocks
namespace Main7A2.ForkOrbit
set_option maxRecDepth 10000
set_option maxHeartbeats 200000
theorem rows_increasing : IncreasingFrom 0 rows := by
  unfold rows
  apply increasing_append rows0 _ 0 inc_0
  change IncreasingFrom 123545 (rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6)
  apply increasing_append rows1 _ 123545 inc_1
  change IncreasingFrom 151757 (rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6)
  apply increasing_append rows2 _ 151757 inc_2
  change IncreasingFrom 158540 (rows3 ++ rows4 ++ rows5 ++ rows6)
  apply increasing_append rows3 _ 158540 inc_3
  change IncreasingFrom 158939 (rows4 ++ rows5 ++ rows6)
  apply increasing_append rows4 _ 158939 inc_4
  change IncreasingFrom 159692 (rows5 ++ rows6)
  apply increasing_append rows5 _ 159692 inc_5
  change IncreasingFrom 159936 (rows6)
  exact inc_6

theorem row_state_unique_linear (r s : Row) (hr : r ∈ rows) (hs : s ∈ rows)
    (he : r.state = s.state) : r = s :=
  unique_of_increasing rows_increasing hr hs he


end Main7A2.ForkOrbit
