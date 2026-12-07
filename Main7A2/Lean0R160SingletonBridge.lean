import Main7A2.Lean0R160OneCubicClosed
import Main7A2.Lean0R159TwoQuarticGeometry
import Main7A2.Lean2R157SingletonFullHigh

open Main7 Finset Main7A2 Main7A2.AuditParity Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget Main7A2.Lean0R147 Main7A2.Lean0R158
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000
namespace Main7A2.Lean0R160
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem two_private_no_cubic (hc : SevenCritical G) (hS : defectSum G≤2)
    (x s : V) (dx : G.degree x=5) (ds : G.degree s=6) (e : G.Adj s x)
    (hfive : ∀ v,G.degree v=5→v=x)
    (hz : (ActualClean G).card=0)
    (hp : (ActualFiveReceivers G).card=1)
    (hn : (PrivateQuarticSupports G).card=1) :
    (degreeClass G 3).card=0 := by
  have h := cubic_at_most_one hc hS x s dx ds e hfive hz hp hn
  by_contra hn'
  exact one_cubic_two_private_impossible hc hS hz hp hn (by omega)

/-- The whole singleton branch reduces to one actual double-quartic
triangle obstruction; no strengthened receiver premise remains. -/
theorem singleton_triangle_obstruction (hc : SevenCritical G) (hS : defectSum G≤2)
    (x : V) (dx : G.degree x=5) (hfive : ∀ v,G.degree v=5→v=x) :
    ∃ a b t : V, a≠b ∧ G.degree a=4 ∧ G.degree b=4 ∧
      t∈fullNeighbours G a∩fullNeighbours G b ∧ (lowHits G t).card=2 ∧
      ((fullNeighbours G t∩fullNeighbours G a).card≥2 ∨
       (fullNeighbours G t∩fullNeighbours G b).card≥2) := by
  classical
  let S := (G.neighborFinset x).filter (fun v => G.degree v=6)
  by_cases hs : 0<S.card
  · have h := singleton_positive_profiles hc hS x dx hfive hs
    dsimp only at h
    rcases h with ⟨_,_,_,_,_,hk⟩|⟨_,_,_,_,_,hk⟩|⟨_,hp,hn,hb,hz,hk⟩
    · exact False.elim (singleton_no_quartic_impossible hc hS x dx hfive hk)
    · exact False.elim (singleton_no_quartic_impossible hc hS x dx hfive hk)
    · rcases hk with hk|hk
      · exact False.elim (singleton_one_quartic_positive_impossible hc hS x dx hfive hs hk hb)
      · obtain ⟨s,hs'⟩ := card_pos.mp hs
        obtain ⟨hsN,ds⟩ := mem_filter.mp hs'
        have hg := two_private_no_cubic hc hS x s dx ds
          ((G.mem_neighborFinset x s).1 hsN).symm hfive hz hp hn
        exact Main7A2.Lean0R159.two_quartic_triangle_obstruction hc hS x dx hfive hk hg hn hb
  · have hfull (q : V) (e : G.Adj x q) : G.degree q=7 := by
      have hmin := critical_adj_degree_sum G hc e
      have hmax := hc.max_degree_le q
      have h4 : G.degree q≠4 := fun h => r44c_no_tight45 G hc hS h dx e.symm
      have h5 : G.degree q≠5 := fun h => e.ne (hfive q h).symm
      have h6 : G.degree q≠6 := by
        intro h
        exact hs (card_pos.mpr ⟨q,mem_filter.mpr ⟨(G.mem_neighborFinset x q).2 e,h⟩⟩)
      omega
    exact False.elim (Main7A2.Lean2R157.singleton_full_high_closed hc hS x dx hfive hfull)

end Main7A2.Lean0R160
#print axioms Main7A2.Lean0R160.two_private_no_cubic
#print axioms Main7A2.Lean0R160.singleton_triangle_obstruction
