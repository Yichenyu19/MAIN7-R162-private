import Main7A2.CollabSixQuarticSaturationPrepare
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.Collab
open Main7A2.AuditGeneralPalette
open Main7A2.AuditSpecial (r46c_generic_exterior_separation r46c_generic_exterior_swap r46c_generic_recolour quartic_pair_ne)
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace SixQuarticSaturation
variable {w y s t : V} (S : SixQuarticSaturation G w y s t)
include S

theorem match_prepared_false (hc : SixCritical G)
    {u z : V} (hwu : w ≠ u) (hus : u ≠ s) (hwz : w ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) {b p q : Fin 6}
    (hb : φ.Missing w b)
    (f : (FanRoot G w y).Adj y u) (g : (FanRoot G w y).Adj u z)
    (hf : φ.colour f = b) (hg : φ.colour g = φ.colour S.legS)
    (hsb : φ.Missing s b)
    (hp : φ.Missing y p) (hps : φ.Missing s p)
    (hq : φ.Missing y q) (hqz : φ.Missing z q) (hpq : p ≠ q) : False := by
  classical
  let c := φ.colour S.legS
  have hys := (fanRoot_spoke_iff.mp S.legS).2.symm
  have hpb : p ≠ b := fun h => hc.no_six_colour ⟨φ.restoreEdge b hb (h ▸ hp)⟩
  have hqb : q ≠ b := fun h => hc.no_six_colour ⟨φ.restoreEdge b hb (h ▸ hq)⟩
  have hpc : p ≠ c := by
    intro h
    apply (mem_filter.mp (S.legS_common hc φ)).2.2
    change φ.Missing y c
    rw [← h]
    exact hp
  have hqc : q ≠ c := by
    intro h
    apply (mem_filter.mp (S.legS_common hc φ)).2.2
    change φ.Missing y c
    rw [← h]
    exact hq
  have hbc : b ≠ c := fun h => hb S.legS h.symm
  have hfne := quartic_pair_ne S.edge.ne.symm hys (v := u)
  have hgne := quartic_pair_ne hwu.symm hus (v := z)
  obtain ⟨ρ,hls,hkeep,hm,hwc,hsc⟩ := r46c_generic_recolour φ S.legS hb hsb
  have hf' := (hkeep f hfne).trans hf
  have hg' := (hkeep g hgne).trans hg
  have hp' := hm (.inl hpb) hp
  have hq' := hm (.inl hqb) hq
  have hps' := hm (.inl hpb) hps
  have hqz' := hm (.inl hqb) hqz
  have hL := ρ.reachable_missing_of_uncolourable hc.no_six_colour c q hwc hq'
  obtain ⟨hsw,_⟩ := r46c_generic_exterior_separation hc.no_six_colour S.edge ρ S.legS.ne.symm hys.symm hwc hq' (.inl hsc)
  obtain ⟨hzw,_⟩ := r46c_generic_exterior_separation hc.no_six_colour S.edge ρ hwz.symm hyz.symm hwc hq' (.inr hqz')
  have huz : (ρ.twoColour c q).Reachable u z :=
    (show (ρ.twoColour c q).Adj u z from ⟨g,.inl hg'⟩).reachable
  let ψ := ρ.kempeSwap c q w
  have hqw : ψ.Missing w q := (ρ.missing_kempeSwap c q q w w SimpleGraph.Reachable.rfl).2
    (by rw [Equiv.swap_apply_right]; exact hwc)
  have hcy : ψ.Missing y c := (ρ.missing_kempeSwap c q c w y hL).2
    (by rw [Equiv.swap_apply_left]; exact hq')
  have hpy := missing_swap_fixed_colour ρ c q p w y hpc hpq hp'
  have hps'' := missing_swap_fixed_colour ρ c q p w s hpc hpq hps'
  have hfb := (six_quartic_swap_edge_fixed ρ c q w f (hf'.trans_ne hbc) (hf'.trans_ne hqb.symm)).trans hf'
  have hlsb := (six_quartic_swap_edge_fixed ρ c q w S.legS (hls.trans_ne hbc) (hls.trans_ne hqb.symm)).trans hls
  have hgc := (ρ.kempeSwap_colour_of_not_reachable c q g (fun h => hzw (h.trans huz).symm)).trans hg'
  obtain ⟨σ,hx,hy,hs,he,_,hsq,_⟩ :=
    r46c_generic_exterior_swap hc.no_six_colour S.edge S.legS.ne.symm hys.symm ψ hqw hpy (.inr hps'')
  have hls' := (he S.legS (hlsb.trans_ne hqb.symm) (hlsb.trans_ne hpb.symm)).trans hlsb
  have hgc' := (he g (hgc.trans_ne hqc.symm) (hgc.trans_ne hpc.symm)).trans hgc
  obtain ⟨τ,_,hkeep',hm',hwb,_⟩ := r46c_generic_recolour σ S.legS ((hx q).2 hqw) (hsq.2 hps'')
  have hb' : τ.Missing w b := hls' ▸ hwb
  have hf'' := (hkeep' f hfne).trans ((hs f).trans hfb)
  have hg'' := (hkeep' g hgne).trans hgc'
  have hcy' := hm' (.inl hqc.symm) ((hy c).2 hcy)
  exact (mem_filter.mp (S.retained_leg_common hc hwu hwz hyz hz τ f g
    (fun h => (mem_filter.mp h).2.1 (hf''.symm ▸ hb')))).2.2 (hg''.symm ▸ hcy')

theorem matching_leg_impossible (hc : SixCritical G)
    {u z : V} (hwu : w ≠ u) (hus : u ≠ s) (hwz : w ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) {b : Fin 6}
    (hb : φ.Missing w b)
    (f : (FanRoot G w y).Adj y u) (g : (FanRoot G w y).Adj u z)
    (hf : φ.colour f = b) (hg : φ.colour g = φ.colour S.legS) : False := by
  classical
  obtain ⟨ρ,hb',hf',hg',hsb⟩ := S.match_prepare_beta hc φ hb f g hf hg
  obtain ⟨ψ,p,hb'',hf'',hg'',hsb',hp,hps⟩ :=
    S.match_prepare_y hc hwu hwz hyz hz ρ hb' f g hf' hg' hsb
  obtain ⟨q,hqz,hqn⟩ := S.low_missing_avoiding hwz hyz hz ψ {ψ.colour S.legT} (by simp)
  have hq : ψ.Missing y q := by
    rcases S.colour_cases hc ψ hb'' q with h | h | h | h
    · exact False.elim (S.match_no_shared_missing hc hwu hwz hyz hz ψ hb'' f g hf'' hg'' hsb' (h ▸ hqz))
    · exact False.elim (hqz g.symm ((ψ.symmetric g.symm).trans (hg''.trans h.symm)))
    · exact False.elim (hqn (by simp [h]))
    · exact h
  have hpq : p ≠ q := fun h => S.match_no_shared_y hc hwu hwz hyz hz ψ hb'' f g hf'' hg'' hp hps (h.symm ▸ hqz)
  exact S.match_prepared_false hc hwu hus hwz hyz hz ψ hb'' f g hf'' hg'' hsb' hp hps hq hqz hpq

theorem retained_full_no_low_leg (hc : SixCritical G)
    {u z : V} (hwu : w ≠ u) (hu : G.degree u = 6) (hwz : w ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G w y) 6)
    (f : (FanRoot G w y).Adj y u) (g : (FanRoot G w y).Adj u z)
    (hf : φ.colour f ∉ commonPresent φ) : False := by
  classical
  obtain ⟨b,hb⟩ := S.root_missing_singleton φ
  have hwb : φ.Missing w b := by
    have h : b ∈ φ.retainedMissing univ w := by rw [hb]; simp
    exact (mem_filter.mp h).2
  have hf' := S.retained_stem_colour φ hwb f hf
  have hg := S.retained_leg_common hc hwu hwz hyz hz φ f g hf
  rw [S.common_pair hc φ] at hg
  simp only [mem_insert,mem_singleton] at hg
  have hs := S.ds
  have ht := S.dt
  have hus : u ≠ s := by intro h; rw [← h] at hs; omega
  have hut : u ≠ t := by intro h; rw [← h] at ht; omega
  exact hg.elim
    (S.matching_leg_impossible hc hwu hus hwz hyz hz φ hwb f g hf')
    (S.flip.matching_leg_impossible hc hwu hut hwz hyz hz φ hwb f g hf')

end SixQuarticSaturation
end Main7A2.Collab
#print axioms Main7A2.Collab.SixQuarticSaturation.match_prepared_false
#print axioms Main7A2.Collab.SixQuarticSaturation.matching_leg_impossible
#print axioms Main7A2.Collab.SixQuarticSaturation.retained_full_no_low_leg
