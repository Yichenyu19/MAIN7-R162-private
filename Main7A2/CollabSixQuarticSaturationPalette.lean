import Main7A2.CollabFourVertexPrivacyTwo
import Main7A2.AuditGeneralPalette
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2.Collab
open Main7A2.AuditGeneralPalette
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The root is a full support of a four vertex, and has two
other actual neighbours of degree at most five. -/
structure SixQuarticSaturation (G : SimpleGraph V) [DecidableRel G.Adj]
    (w y s t : V) where
  edge : G.Adj w y
  dw : G.degree w = 6
  dy : G.degree y = 4
  ds : G.degree s ≤ 4
  dt : G.degree t ≤ 4
  st : s ≠ t
  legS : (FanRoot G w y).Adj w s
  legT : (FanRoot G w y).Adj w t

namespace SixQuarticSaturation
variable {w y s t : V} (S : SixQuarticSaturation G w y s t)
include S

theorem flip : SixQuarticSaturation G w y t s :=
  ⟨S.edge,S.dw,S.dy,S.dt,S.ds,S.st.symm,S.legT,S.legS⟩

theorem root_missing_singleton (φ : ProperEdgeColouring (FanRoot G w y) 6) :
    ∃ b : Fin 6, φ.retainedMissing univ w = {b} := by
  classical
  have h := φ.degree_add_fanMissing S.edge w
  simp only [S.dw,true_or,ite_true] at h
  exact card_eq_one.mp (by omega : (φ.retainedMissing univ w).card = 1)

theorem root_missing_eq (φ : ProperEdgeColouring (FanRoot G w y) 6)
    {b : Fin 6} (hb : φ.Missing w b) :
    φ.retainedMissing univ w = {b} := by
  classical
  obtain ⟨a,ha⟩ := S.root_missing_singleton φ
  have h : b ∈ φ.retainedMissing univ w := mem_filter.mpr ⟨mem_univ _,hb⟩
  rw [ha,mem_singleton] at h
  rw [ha,h]

/-- Two low leaves and the root quartic fill the fan's entire
deficit budget. Neither of the two low edges can have a colour
missing at the quartic. -/
theorem legS_common (hc : SixCritical G)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) :
    φ.colour S.legS ∈ commonPresent φ := by
  classical
  by_contra hn
  have hsy := (fanRoot_spoke_iff.mp S.legS).2
  have hty := (fanRoot_spoke_iff.mp S.legT).2
  have hys : φ.Missing y (φ.colour S.legS) := by
    by_contra h
    exact hn (mem_filter.mpr ⟨mem_univ _,fun h' => h' S.legS rfl,h⟩)
  obtain ⟨b,hb⟩ := S.root_missing_singleton φ
  have hwb : φ.Missing w b := by
    have h : b ∈ φ.retainedMissing univ w := by rw [hb]; simp
    exact (mem_filter.mp h).2
  have hfan : φ.IsVizingFan ({y,s} : Finset V) := by
    have h : φ.IsVizingFan (insert s ({y} : Finset V)) :=
      .insert .root (by simp) (by simp [hsy]) S.legS hys
    have he : insert s ({y} : Finset V) = {y,s} := by
      ext v
      simp [or_comm]
    exact he ▸ h
  let A := φ.retainedMissing univ y
  let B := φ.retainedMissing univ s
  let C := φ.retainedMissing univ w
  have hA := φ.degree_add_fanMissing S.edge y
  simp only [S.dy,or_true,ite_true] at hA
  have hB := φ.degree_add_fanMissing S.edge s
  simp only [S.legS.ne.symm,hsy,or_self,ite_false,Nat.add_zero] at hB
  have hC := φ.degree_add_fanMissing S.edge w
  simp only [S.dw,true_or,ite_true] at hC
  have hAB : Disjoint A B := by
    apply disjoint_left.mpr
    intro q hq hq'
    exact hfan.missing_disjoint S.edge hc.no_six_colour hwb
      (by simp : y ∈ ({y,s} : Finset V)) (by simp : s ∈ ({y,s} : Finset V))
      hsy.symm (mem_filter.mp hq).2 (mem_filter.mp hq').2
  have hABC : Disjoint (A ∪ B) C := by
    apply disjoint_left.mpr
    intro q hq hqc
    rcases mem_union.mp hq with hq | hq
    · exact hfan.no_common_missing_with_centre S.edge hc.no_six_colour
        (by simp : y ∈ ({y,s} : Finset V)) (mem_filter.mp hqc).2 (mem_filter.mp hq).2
    · exact hfan.no_common_missing_with_centre S.edge hc.no_six_colour
        (by simp : s ∈ ({y,s} : Finset V)) (mem_filter.mp hqc).2 (mem_filter.mp hq).2
  have hU : (A ∪ B) ∪ C = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint hABC,card_union_of_disjoint hAB,card_univ,Fintype.card_fin]
    change 4 + A.card = 7 at hA
    change G.degree s + B.card = 6 at hB
    change 6 + C.card = 7 at hC
    have hs := S.ds
    omega
  have htmem : φ.colour S.legT ∈ (A ∪ B) ∪ C := by rw [hU]; simp
  have htAB : φ.colour S.legT ∈ A ∪ B := (mem_union.mp htmem).resolve_right
    (fun h => (mem_filter.mp h).2 S.legT rfl)
  have htn : t ∉ ({y,s} : Finset V) := by simp [hty,S.st.symm]
  have hf' : φ.IsVizingFan (insert t ({y,s} : Finset V)) := by
    rcases mem_union.mp htAB with h | h
    · exact .insert hfan (by simp : y ∈ ({y,s} : Finset V)) htn S.legT (mem_filter.mp h).2
    · exact .insert hfan (by simp : s ∈ ({y,s} : Finset V)) htn S.legT (mem_filter.mp h).2
  have hcount := φ.degree_add_fanMissing S.edge t
  simp only [S.legT.ne.symm,hty,or_self,ite_false,Nat.add_zero] at hcount
  have ht := S.dt
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ t).card by omega)
  have hqt := (mem_filter.mp hq).2
  have hqU : q ∈ (A ∪ B) ∪ C := by rw [hU]; simp
  rcases mem_union.mp hqU with hqAB | hqC
  · rcases mem_union.mp hqAB with hqA | hqB
    · exact hf'.missing_disjoint S.edge hc.no_six_colour hwb
        (by simp : y ∈ insert t ({y,s} : Finset V)) (by simp : t ∈ insert t ({y,s} : Finset V))
        hty.symm (mem_filter.mp hqA).2 hqt
    · exact hf'.missing_disjoint S.edge hc.no_six_colour hwb
        (by simp : s ∈ insert t ({y,s} : Finset V)) (by simp : t ∈ insert t ({y,s} : Finset V))
        S.st (mem_filter.mp hqB).2 hqt
  · exact hf'.no_common_missing_with_centre S.edge hc.no_six_colour
      (by simp : t ∈ insert t ({y,s} : Finset V)) (mem_filter.mp hqC).2 hqt

theorem legT_common (hc : SixCritical G)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) :
    φ.colour S.legT ∈ commonPresent φ := S.flip.legS_common hc φ

theorem common_pair (hc : SixCritical G)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) :
    commonPresent φ = {φ.colour S.legS,φ.colour S.legT} := by
  classical
  have hR := commonPresent_card hc.no_six_colour S.edge φ
  rw [S.dw,S.dy] at hR
  symm
  apply eq_of_subset_of_card_le
  · intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with hq | hq
    · rw [hq]; exact S.legS_common hc φ
    · rw [hq]; exact S.legT_common hc φ
  · rw [card_pair (φ.proper S.legS S.legT S.st)]; omega

theorem colour_cases (hc : SixCritical G)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) {b : Fin 6}
    (hb : φ.Missing w b) (q : Fin 6) :
    q = b ∨ q = φ.colour S.legS ∨ q = φ.colour S.legT ∨ φ.Missing y q := by
  classical
  by_cases hw : φ.Missing w q
  · have h : q ∈ φ.retainedMissing univ w := mem_filter.mpr ⟨mem_univ _,hw⟩
    rw [S.root_missing_eq φ hb,mem_singleton] at h
    exact .inl h
  by_cases hy : φ.Missing y q
  · exact .inr (.inr (.inr hy))
  have h : q ∈ commonPresent φ := mem_filter.mpr ⟨mem_univ _,hw,hy⟩
  rw [S.common_pair hc φ] at h
  simp only [mem_insert,mem_singleton] at h
  exact .inr (h.elim Or.inl (fun h => .inr (.inl h)))

/-- Every missing colour at the quartic is connected to the
saturated full support against either common colour. -/
theorem common_root_link (hc : SixCritical G)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) {p c : Fin 6}
    (hp : φ.Missing y p) (hcR : c ∈ commonPresent φ) :
    (φ.twoColour p c).Reachable y w := by
  classical
  by_contra hsep
  have hcy : (φ.kempeSwap p c y).Missing y c :=
    (φ.missing_kempeSwap p c c y y SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hp)
  rw [S.common_pair hc φ] at hcR
  simp only [mem_insert,mem_singleton] at hcR
  rcases hcR with h | h
  · have hcol := φ.kempeSwap_colour_of_not_reachable p c S.legS hsep
    exact (mem_filter.mp (S.legS_common hc (φ.kempeSwap p c y))).2.2
      (hcol.symm ▸ (h ▸ hcy))
  · have hcol := φ.kempeSwap_colour_of_not_reachable p c S.legT hsep
    exact (mem_filter.mp (S.legT_common hc (φ.kempeSwap p c y))).2.2
      (hcol.symm ▸ (h ▸ hcy))

end SixQuarticSaturation
end Main7A2.Collab
#print axioms Main7A2.Collab.SixQuarticSaturation.root_missing_singleton
#print axioms Main7A2.Collab.SixQuarticSaturation.root_missing_eq
#print axioms Main7A2.Collab.SixQuarticSaturation.legS_common
#print axioms Main7A2.Collab.SixQuarticSaturation.legT_common
#print axioms Main7A2.Collab.SixQuarticSaturation.common_pair
#print axioms Main7A2.Collab.SixQuarticSaturation.colour_cases
#print axioms Main7A2.Collab.SixQuarticSaturation.common_root_link
