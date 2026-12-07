# R166 independent endpoint check and replay checkpoint

2026-12-07. R162 frozen proof source unchanged.

Fresh project replay: commands xHXztGH89ZzjJ9DSdRXizHOn and DFXag3FntGp4HH6xOsRB9oVs both exited 0. Confirmed prefix indices 1–15/1167, failure count 0. Independent output count 15. AuditBetaRoot also printed standard three axioms. Next index 16. No claim of complete clean rebuild.

Separate endpoint verification: command ZfgPPM9wPGEzJUbkNStca2jK ran `lean -j1 Verify.lean` from frozen snapshot with LEAN_PATH explicitly set to the original project's existing compiled artifacts and pinned upstream package caches. VERIFY_EXIT=0. This is an actual rerun of the release wrapper, not a clean replay of its imports.

Output: `Main7A2.Lean1R143.main7_verified.{u} {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hc : SevenCritical G) : 3 * vertexCount + 2 ≤ edgeCount G`.

Axioms: `'main7_release_check' depends on axioms: [propext, Classical.choice, Quot.sound]`. No sorryAx/custom axioms in this check. Printed SevenCritical fields connected, max_degree_le, has_degree_seven, no_seven_colour, edge_deletion_seven_colour; printed vertexCount as Fintype.card and edgeCount as edgeFinset.card.

Current local constraints: snapshot lacks `.lake/packages`; Lake target build syntax verified with `lake help build`, actual Lake clean-target switch not yet executed. Existing-artifact audit is separate from independent clean replay. Other observed Lean tasks are Harvest A1 and A2; no evidence of lean1/lean2 new task delivery. Coordination file written. No proof publication or source modification.
