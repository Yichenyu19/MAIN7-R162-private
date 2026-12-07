import Main7A2.AuditSpecialFiveSwitch
import Main7A2.AuditFanMigration

open Main7 Main7.ProperEdgeColouring Finset Main7A2.AuditReceiver Main7A2.AuditSpecial
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r36c_owner_retained_low_gamma (hc : SevenCritical G)
    {x y u t : V} (hxy : G.Adj x y) (hx : G.degree x = 3)
    (hu : G.degree u = 7) (ht : G.degree t ≤ 5) (htx : t ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ)
    (e : (FanRoot G x y).Adj x u) (hmy : φ.Missing y (φ.colour e))
    (he : φ.colour e ≠ γ) (f : (FanRoot G x y).Adj u t) :
    φ.colour f = γ := by
  classical
  obtain ⟨ψ,hm,_⟩ := φ.exists_fanMove hxy e hmy
  have hpu : ¬ ψ.Missing u γ := by
    intro h
    have hcard := ψ.degree_add_fanMissing (fanRoot_adj_iff.mp e).1 u
    simp only [hu,or_true,ite_true] at hcard
    have hβ := AuditMigration.new_leaf_missing hm e
    exact he (Finset.card_le_one.mp (by omega : (ψ.retainedMissing univ u).card ≤ 1)
      (φ.colour e) (by simp [retainedMissing,hβ]) γ (by simp [retainedMissing,h]))
  have f' : (FanRoot G x u).Adj u t :=
    (fanRoot_adj_of_ne (fanRoot_adj_iff.mp f.symm).1 htx f.ne.symm).symm
  exact (hm.colour_kept f f').symm.trans
    (second_low_stem_gamma hc (fanRoot_adj_iff.mp e).1 hx hu ht htx ψ γ
      (fun h => hpx ((hm.missing_centre γ).1 h)) hpu f')

end Main7A2
#print axioms Main7A2.r36c_owner_retained_low_gamma
