import Main7A2.R29CForkOrbitRows
open Finset
namespace Main7A2.ForkOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def checkRow (r : Row) : Bool := decide (rowOK r)

theorem checked_test : (rows.take 8).all checkRow = true := by decide
end Main7A2.ForkOrbit
#print axioms Main7A2.ForkOrbit.checked_test
