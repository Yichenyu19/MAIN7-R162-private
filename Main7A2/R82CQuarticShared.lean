import Main7A2.R82CQuarticTwoPrivate
open Main7 Finset Main7A2.AuditSpecial Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A 4--5 root with three full neighbours has at most one shared
full support, even when sharing is measured across all low degrees. -/
theorem quartic_three_full_shared_unique (hc : SixCritical G)
    {a b q z : V} (ha : G.degree a=4) (hb : G.degree b=5)
    (e : G.Adj b a) (hf : (FullRow G a).card=3)
    (hq : q∈FullRow G a) (ez : G.Adj q z) (hz : G.degree z≤4)
    (hza : z≠a) :
    ∀ p ∈ (FullRow G a).erase q, ∀ w, G.Adj p w → G.degree w≤4 → w=a := by
  classical
  have hgood := r99_nearGoodSix_any G (edge_minimal hc) hc.degree_le_six e
    (by omega : G.degree b≤5) (by omega : G.degree a≤5) (by omega)
  have hzb : z≠b := by intro h; rw [h,hb] at hz; omega
  have hn : q∉GoodSixSlots G a b := by
    intro h
    have hh := (mem_filter.mp h).2.2.2 z hza hzb ez
    omega
  have hsub : GoodSixSlots G a b ⊆ (FullRow G a).erase q := by
    intro p hp
    obtain ⟨hpN,_,hp6,_⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨fun he => hn (he ▸ hp),mem_filter.mpr ⟨hpN,hp6⟩⟩
  have he : GoodSixSlots G a b=(FullRow G a).erase q :=
    eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hq,hf]; omega)
  intro p hp w epw hw
  by_contra hwa
  have hwb : w≠b := by intro h; rw [h,hb] at hw; omega
  have hh := (mem_filter.mp (he.symm ▸ hp)).2.2.2 w hwa hwb epw
  omega

/-- If a quartic has a quartic neighbour then all its full supports
can meet at most those two low vertices. In particular a support
with three distinct low neighbours forces the quartic to have no
quartic neighbour. -/
theorem quartic_crowd_excludes_pair (hc : SixCritical G)
    {a q z t : V} (ha : G.degree a=4) (hq : G.degree q=6)
    (e : G.Adj a q) (ez : G.Adj q z) (et : G.Adj q t)
    (hz : G.degree z≤4) (ht : G.degree t≤4)
    (hza : z≠a) (hta : t≠a) (hzt : z≠t) :
    ∀ b, G.Adj a b → G.degree b≠4 := by
  intro b eb hb
  have hz' := four_pair_support_private hc ha hb eb.symm hq e ez hz
  have ht' := four_pair_support_private hc ha hb eb.symm hq e et ht
  exact hzt ((hz'.resolve_left hza).trans (ht'.resolve_left hta).symm)

end Main7A2.SixDensityLocal
#print axioms Main7A2.SixDensityLocal.quartic_three_full_shared_unique
#print axioms Main7A2.SixDensityLocal.quartic_crowd_excludes_pair
