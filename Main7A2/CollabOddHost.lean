import Main7A2.CollabReserveLift
import Main7A2.R69CSmallKernelSpanning
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Collab
open SixSupport
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Odd minimum-five graph: for every specified nonfull exposed
vertex, there is an actual matching whose removal gives a spanning
edge-minimal six-obstruction, conditional only on kernel density. -/
theorem odd_exposed_critical_host (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hodd : Odd (Fintype.card V)) (a : V) (ha : G.degree a ≠ 7)
    (density : KernelDensity V) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = {v : V | v ≠ a} ∧
      EdgeMinimalObstruction (G.deleteEdges M.edgeSet) 6 := by
  classical
  obtain ⟨M,hm,hverts⟩ := small_odd_actual_matching hc hS hmin hodd a
  letI : DecidableRel (G.deleteEdges M.edgeSet).Adj := Classical.decRel _
  have hcover (v : V) (h7 : G.degree v = 7) : v ∈ M.verts := by
    rw [hverts]
    intro he
    exact ha (he ▸ h7)
  have hu : (univ.filter (fun v : V => v ∉ M.verts)).card ≤ 1 := by
    have he : univ.filter (fun v : V => v ∉ M.verts) = {a} := by
      ext v
      simp [hverts]
    rw [he,card_singleton]
  have hn := r68c_min_five_odd_order_bound hc hS hmin (Nat.not_even_iff_odd.mpr hodd)
  have h := r69c_small_matching_critical hc hS hmin hm hcover hu hn density
  exact ⟨M,hm,hverts,h.1⟩

end Main7A2.Collab
#print axioms Main7A2.Collab.odd_exposed_critical_host
