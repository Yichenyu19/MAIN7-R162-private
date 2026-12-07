import Main7A2.Lean2EqualityQuarticOpsLight

/-! Exact mathematical proof bodies inherited from the seven
CollabSixQuarticSaturation modules (Palette through Closed).
Only imports and namespace differ. This is a dependency-light
compilation entry, not an independent new proof. -/

open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.Lean2Equality.Physical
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



omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem six_quartic_swap_edge_fixed {P : SimpleGraph V} (φ : ProperEdgeColouring P 6)
    (a b : Fin 6) (r : V) {v w : V} (e : P.Adj v w)
    (ha : φ.colour e ≠ a) (hb : φ.colour e ≠ b) :
    (φ.kempeSwap a b r).colour e = φ.colour e := by
  by_cases hr : (φ.twoColour a b).Reachable r v
  · rw [φ.kempeSwap_colour_of_reachable a b e hr,Equiv.swap_apply_of_ne_of_ne ha hb]
  · exact φ.kempeSwap_colour_of_not_reachable a b e hr

namespace SixQuarticSaturation
variable {w y s t : V} (S : SixQuarticSaturation G w y s t)
include S

theorem y_missing_avoiding (φ : ProperEdgeColouring (FanRoot G w y) 6)
    (K : Finset (Fin 6)) (hK : K.card ≤ 2) :
    ∃ p, φ.Missing y p ∧ p ∉ K := by
  classical
  have h := φ.degree_add_fanMissing S.edge y
  simp only [S.dy,or_true,ite_true] at h
  obtain ⟨p,hp,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show K.card < (φ.retainedMissing univ y).card by omega)
  exact ⟨p,(mem_filter.mp hp).2,hn⟩

theorem low_missing_avoiding {z : V} (hwz : w ≠ z) (hyz : y ≠ z)
    (hz : G.degree z ≤ 4) (φ : ProperEdgeColouring (FanRoot G w y) 6)
    (K : Finset (Fin 6)) (hK : K.card ≤ 1) :
    ∃ p, φ.Missing z p ∧ p ∉ K := by
  classical
  have h := φ.degree_add_fanMissing S.edge z
  simp only [hwz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at h
  obtain ⟨p,hp,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show K.card < (φ.retainedMissing univ z).card by omega)
  exact ⟨p,(mem_filter.mp hp).2,hn⟩

theorem retained_stem_colour (φ : ProperEdgeColouring (FanRoot G w y) 6)
    {u : V} {b : Fin 6} (hb : φ.Missing w b)
    (f : (FanRoot G w y).Adj y u) (hf : φ.colour f ∉ commonPresent φ) :
    φ.colour f = b := by
  classical
  have h : φ.Missing w (φ.colour f) := by
    by_contra hn
    exact hf (mem_filter.mpr ⟨mem_univ _,hn,fun h => h f rfl⟩)
  have hm : φ.colour f ∈ φ.retainedMissing univ w := mem_filter.mpr ⟨mem_univ _,h⟩
  rw [S.root_missing_eq φ hb,mem_singleton] at hm
  exact hm

/-- When a retained exterior leg uses a four-side missing
colour, a different four-side vacancy at the first saturated
leaf gives a contradiction in one actual root component. -/
theorem outside_leg_no_leaf_y_vacancy (hc : SixCritical G)
    {u z : V} (hwu : w ≠ u) (hwz : w ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G w y) 6)
    {b p : Fin 6} (hb : φ.Missing w b)
    (f : (FanRoot G w y).Adj y u) (g : (FanRoot G w y).Adj u z)
    (hf : φ.colour f = b) (hgy : φ.Missing y (φ.colour g))
    (hp : φ.Missing y p) (hps : φ.Missing s p) (hpg : p ≠ φ.colour g) : False := by
  classical
  let c := φ.colour S.legS
  let k := φ.colour g
  have hcR := S.legS_common hc φ
  have hpc : p ≠ c := by
    intro h
    apply (mem_filter.mp hcR).2.2
    change φ.Missing y c
    rw [← h]
    exact hp
  have hpb : p ≠ b := fun h => hc.no_six_colour ⟨φ.restoreEdge b hb (h ▸ hp)⟩
  have hbc : b ≠ c := fun h => hb S.legS h.symm
  have hkc : k ≠ c := by
    intro h
    apply (mem_filter.mp hcR).2.2
    change φ.Missing y c
    rw [← h]
    exact hgy
  have hfout : φ.colour f ∉ commonPresent φ := fun h => (mem_filter.mp h).2.1 (hf.symm ▸ hb)
  have hgout : φ.colour g ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hgy
  have hsubset : φ.retainedMissing univ z ⊆ commonPresent φ := by
    intro a ha
    exact r46c_retained_arm_missing_subset hc.no_six_colour S.edge (by rw [S.dw]) (by rw [S.dy]; decide) hwu hwz hyz φ f g hfout hgout (mem_filter.mp ha).2
  have hcount := φ.degree_add_fanMissing S.edge z
  simp only [hwz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hcount
  have hC := commonPresent_card hc.no_six_colour S.edge φ
  rw [S.dw,S.dy] at hC
  have heq : φ.retainedMissing univ z = commonPresent φ :=
    eq_of_subset_of_card_le hsubset (by omega)
  have hzc : φ.Missing z c := (mem_filter.mp (heq.symm ▸ hcR)).2
  have hzp : ¬ φ.Missing z p := fun h =>
    (mem_filter.mp (hsubset (mem_filter.mpr ⟨mem_univ _,h⟩))).2.2 hp
  have hsz : s ≠ z := by
    intro h
    subst z
    exact hzc S.legS.symm (φ.symmetric S.legS.symm)
  have hys := (fanRoot_spoke_iff.mp S.legS).2.symm
  have hL : (φ.twoColour p c).Reachable y s :=
    (S.common_root_link hc φ hp hcR).trans
      (show (φ.twoColour p c).Adj w s from ⟨S.legS,.inr rfl⟩).reachable
  have hsep := φ.three_kempe_ends_separate hys hyz hsz
    (NearOrbit.endpoint_of_missing_present φ hp (mem_filter.mp hcR).2.2)
    (NearOrbit.endpoint_of_missing_present φ hps (fun h => h S.legS.symm (φ.symmetric S.legS.symm)))
    (NearOrbit.endpoint_of_present_missing φ hzp hzc) hL
  let ψ := φ.kempeSwap p c y
  have hb' := missing_swap_fixed_colour φ p c b y w hpb.symm hbc hb
  have hf' : ψ.colour f = b :=
    (six_quartic_swap_edge_fixed φ p c y f (hf.trans_ne hpb.symm) (hf.trans_ne hbc)).trans hf
  have hg' : ψ.colour g = k :=
    six_quartic_swap_edge_fixed φ p c y g hpg.symm hkc
  have hgy' : ψ.Missing y k := missing_swap_fixed_colour φ p c k y y hpg.symm hkc hgy
  have hcy' : ψ.Missing y c :=
    (φ.missing_kempeSwap p c c y y SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hp)
  have hzc' := (φ.missing_kempeSwap_of_not_reachable p c c y z hsep).2 hzc
  have hfout' : ψ.colour f ∉ commonPresent ψ := fun h => (mem_filter.mp h).2.1 (hf'.symm ▸ hb')
  have hgout' : ψ.colour g ∉ commonPresent ψ := fun h => (mem_filter.mp h).2.2 (hg'.symm ▸ hgy')
  exact (mem_filter.mp (r46c_retained_arm_missing_subset hc.no_six_colour S.edge (by rw [S.dw]) (by rw [S.dy]; decide)
    hwu hwz hyz ψ f g hfout' hgout' hzc')).2.2 hcy'

/-- Saturation excludes every retained low leg coloured
outside the common pair. No low-endpoint identity is assumed. -/
theorem retained_leg_common (hc : SixCritical G)
    {u z : V} (hwu : w ≠ u) (hwz : w ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G w y) 6)
    (f : (FanRoot G w y).Adj y u) (g : (FanRoot G w y).Adj u z)
    (hf : φ.colour f ∉ commonPresent φ) : φ.colour g ∈ commonPresent φ := by
  classical
  by_contra hgout
  obtain ⟨b,hb⟩ := S.root_missing_singleton φ
  have hwb : φ.Missing w b := by
    have h : b ∈ φ.retainedMissing univ w := by rw [hb]; simp
    exact (mem_filter.mp h).2
  have hfb := S.retained_stem_colour φ hwb f hf
  let k := φ.colour g
  have hkb : k ≠ b := fun h => φ.proper g f.symm hyz.symm
    (h.trans (hfb.symm.trans (φ.symmetric f.symm).symm))
  have hky : φ.Missing y k := by
    rcases S.colour_cases hc φ hwb k with h | h | h | h
    · exact False.elim (hkb h)
    · apply False.elim
      apply hgout
      change k ∈ commonPresent φ
      rw [h]
      exact S.legS_common hc φ
    · apply False.elim
      apply hgout
      change k ∈ commonPresent φ
      rw [h]
      exact S.legT_common hc φ
    · exact h
  have hsy := (fanRoot_spoke_iff.mp S.legS).2
  have hsw := S.legS.ne.symm
  have beta_bad (ρ : ProperEdgeColouring (FanRoot G w y) 6)
      (hb' : ρ.Missing w b) (hfb' : ρ.colour f = b)
      (hg' : ρ.colour g = k) (hky' : ρ.Missing y k)
      (hsb : ρ.Missing s b) : False := by
    obtain ⟨p,hp,hpn⟩ := S.y_missing_avoiding ρ {k} (by simp)
    have hpk : p ≠ k := by simpa using hpn
    obtain ⟨ψ,hx,hy,hs,he,_,_,hps⟩ :=
      r46c_generic_exterior_swap hc.no_six_colour S.edge hsw hsy ρ hb' hp (.inl hsb)
    have hd' : ψ.colour g = k := (he g (hg'.trans_ne hkb) (hg'.trans_ne hpk.symm)).trans hg'
    exact S.outside_leg_no_leaf_y_vacancy hc hwu hwz hyz hz ψ
      ((hx b).2 hb') f g ((hs f).trans hfb') (hd'.symm ▸ ((hy k).2 hky'))
      ((hy p).2 hp) (hps.2 hsb) (fun h => hpk (h.trans hd'))
  obtain ⟨m,hms,hmn⟩ := S.low_missing_avoiding hsw.symm hsy.symm S.ds φ {φ.colour S.legT} (by simp)
  rcases S.colour_cases hc φ hwb m with hm | hm | hm | hm
  · exact beta_bad φ hwb hfb rfl hky (hm ▸ hms)
  · exact hms S.legS.symm ((φ.symmetric S.legS.symm).trans hm.symm)
  · exact hmn (by simp [hm])
  by_cases hmk : m = k
  · have hks : φ.Missing s k := hmk ▸ hms
    obtain ⟨hwsep,hysep⟩ := r46c_generic_exterior_separation hc.no_six_colour S.edge φ hsw hsy hwb hky (.inr hks)
    let ψ := φ.kempeSwap b k s
    have hfb' : ψ.colour f = b := (φ.kempeSwap_colour_of_not_reachable b k f hysep).trans hfb
    have hyu : (φ.twoColour b k).Reachable y u :=
      (show (φ.twoColour b k).Adj y u from ⟨f,.inl hfb⟩).reachable
    have husep : ¬ (φ.twoColour b k).Reachable s u := fun h => hysep (h.trans hyu.symm)
    have hg' : ψ.colour g = k := φ.kempeSwap_colour_of_not_reachable b k g husep
    have hsb' : ψ.Missing s b :=
      (φ.missing_kempeSwap b k b s s SimpleGraph.Reachable.rfl).2
        (by rw [Equiv.swap_apply_left]; exact hks)
    exact beta_bad ψ ((φ.missing_kempeSwap_of_not_reachable b k b s w hwsep).2 hwb)
      hfb' hg' ((φ.missing_kempeSwap_of_not_reachable b k k s y hysep).2 hky) hsb'
  · exact S.outside_leg_no_leaf_y_vacancy hc hwu hwz hyz hz φ hwb f g hfb hky hm hms hmk

end SixQuarticSaturation


namespace SixQuarticSaturation
variable {w y s t : V} (S : SixQuarticSaturation G w y s t)
include S

theorem match_no_shared_y (hc : SixCritical G)
    {u z : V} (hwu : w ≠ u) (hwz : w ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) {b p : Fin 6}
    (hb : φ.Missing w b)
    (f : (FanRoot G w y).Adj y u) (g : (FanRoot G w y).Adj u z)
    (hf : φ.colour f = b) (hg : φ.colour g = φ.colour S.legS)
    (hp : φ.Missing y p) (hps : φ.Missing s p) (hpz : φ.Missing z p) : False := by
  classical
  let c := φ.colour S.legS
  have hcR := S.legS_common hc φ
  have hsz : s ≠ z := by
    intro h
    subst z
    exact φ.proper S.legS.symm g.symm hwu
      ((φ.symmetric S.legS.symm).trans (hg.symm.trans (φ.symmetric g.symm).symm))
  have hpb : p ≠ b := fun h => hc.no_six_colour ⟨φ.restoreEdge b hb (h ▸ hp)⟩
  have hbc : b ≠ c := fun h => hb S.legS h.symm
  have hL : (φ.twoColour p c).Reachable y s :=
    (S.common_root_link hc φ hp hcR).trans
      (show (φ.twoColour p c).Adj w s from ⟨S.legS,.inr rfl⟩).reachable
  have hsep := φ.three_kempe_ends_separate (fanRoot_spoke_iff.mp S.legS).2.symm hyz hsz
    (NearOrbit.endpoint_of_missing_present φ hp (mem_filter.mp hcR).2.2)
    (NearOrbit.endpoint_of_missing_present φ hps (fun h => h S.legS.symm (φ.symmetric S.legS.symm)))
    (NearOrbit.endpoint_of_missing_present φ hpz (fun h => h g.symm ((φ.symmetric g.symm).trans hg))) hL
  have huz : (φ.twoColour p c).Reachable u z :=
    (show (φ.twoColour p c).Adj u z from ⟨g,.inr hg⟩).reachable
  let ψ := φ.kempeSwap p c y
  have hb' := missing_swap_fixed_colour φ p c b y w hpb.symm hbc hb
  have hf' : ψ.colour f = b :=
    (six_quartic_swap_edge_fixed φ p c y f (hf.trans_ne hpb.symm) (hf.trans_ne hbc)).trans hf
  have hg' : ψ.colour g = c :=
    (φ.kempeSwap_colour_of_not_reachable p c g (fun h => hsep (h.trans huz))).trans hg
  have hcy : ψ.Missing y c :=
    (φ.missing_kempeSwap p c c y y SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hp)
  exact (mem_filter.mp (S.retained_leg_common hc hwu hwz hyz hz ψ f g
    (fun h => (mem_filter.mp h).2.1 (hf'.symm ▸ hb')))).2.2 (hg'.symm ▸ hcy)

theorem match_no_shared_beta (hc : SixCritical G)
    {u z : V} (hwu : w ≠ u) (hwz : w ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) {b : Fin 6}
    (hb : φ.Missing w b)
    (f : (FanRoot G w y).Adj y u) (g : (FanRoot G w y).Adj u z)
    (hf : φ.colour f = b) (hg : φ.colour g = φ.colour S.legS)
    (hsb : φ.Missing s b) (hzb : φ.Missing z b) : False := by
  classical
  obtain ⟨p,hp,_⟩ := S.y_missing_avoiding φ ∅ (by simp)
  obtain ⟨hsw,_⟩ := r46c_generic_exterior_separation hc.no_six_colour S.edge φ S.legS.ne.symm
    (fanRoot_spoke_iff.mp S.legS).2 hb hp (.inl hsb)
  obtain ⟨hzw,_⟩ := r46c_generic_exterior_separation hc.no_six_colour S.edge φ hwz.symm hyz.symm hb hp (.inl hzb)
  have hL := φ.reachable_missing_of_uncolourable hc.no_six_colour b p hb hp
  let ψ := φ.kempeSwap b p w
  have hpw : ψ.Missing w p := (φ.missing_kempeSwap b p p w w SimpleGraph.Reachable.rfl).2
    (by rw [Equiv.swap_apply_right]; exact hb)
  have hby : ψ.Missing y b := (φ.missing_kempeSwap b p b w y hL).2
    (by rw [Equiv.swap_apply_left]; exact hp)
  have hfb : ψ.colour f = p := by
    rw [φ.kempeSwap_colour_of_reachable b p f hL,hf,Equiv.swap_apply_left]
  have hcb : φ.colour S.legS ≠ b := hb S.legS
  have hcp : φ.colour S.legS ≠ p := fun h => (mem_filter.mp (S.legS_common hc φ)).2.2 (h.symm ▸ hp)
  have hgs := six_quartic_swap_edge_fixed φ b p w g (hg.trans_ne hcb) (hg.trans_ne hcp)
  have hls := six_quartic_swap_edge_fixed φ b p w S.legS hcb hcp
  exact S.match_no_shared_y hc hwu hwz hyz hz ψ hpw f g hfb
    (hgs.trans (hg.trans hls.symm)) hby
    ((φ.missing_kempeSwap_of_not_reachable b p b w s (fun h => hsw h.symm)).2 hsb)
    ((φ.missing_kempeSwap_of_not_reachable b p b w z (fun h => hzw h.symm)).2 hzb)

end SixQuarticSaturation


namespace SixQuarticSaturation
variable {w y s t : V} (S : SixQuarticSaturation G w y s t)
include S

theorem other_endpoint_separated (hc : SixCritical G)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) {p : Fin 6}
    (hp : φ.Missing y p) (htp : φ.Missing t p) {v : V}
    (hyv : y ≠ v) (htv : t ≠ v)
    (hv : φ.Missing v (φ.colour S.legT)) :
    ¬ (φ.twoColour p (φ.colour S.legT)).Reachable y v := by
  classical
  intro h
  by_cases hvp : φ.Missing v p
  · exact hyv (NearOrbit.isolated_of_two_missing φ hvp hv h.symm)
  · have hL := (S.common_root_link hc φ hp (S.legT_common hc φ)).trans
        (show (φ.twoColour p (φ.colour S.legT)).Adj w t from ⟨S.legT,.inr rfl⟩).reachable
    exact φ.three_kempe_ends_separate (fanRoot_spoke_iff.mp S.legT).2.symm hyv htv
      (NearOrbit.endpoint_of_missing_present φ hp (mem_filter.mp (S.legT_common hc φ)).2.2)
      (NearOrbit.endpoint_of_missing_present φ htp (fun h' => h' S.legT.symm (φ.symmetric S.legT.symm)))
      (NearOrbit.endpoint_of_present_missing φ hvp hv) hL h

theorem match_no_shared_other_prepared (hc : SixCritical G)
    {u z : V} (hwu : w ≠ u) (hwz : w ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) {b p : Fin 6}
    (hb : φ.Missing w b)
    (f : (FanRoot G w y).Adj y u) (g : (FanRoot G w y).Adj u z)
    (hf : φ.colour f = b) (hg : φ.colour g = φ.colour S.legS)
    (hsd : φ.Missing s (φ.colour S.legT)) (hzd : φ.Missing z (φ.colour S.legT))
    (hp : φ.Missing y p) (htp : φ.Missing t p) : False := by
  classical
  let d := φ.colour S.legT
  have htz : t ≠ z := by
    intro h
    subst z
    exact hzd S.legT.symm (φ.symmetric S.legT.symm)
  have hys := (fanRoot_spoke_iff.mp S.legS).2.symm
  have hsepS := S.other_endpoint_separated hc φ hp htp hys S.st.symm hsd
  have hsepZ := S.other_endpoint_separated hc φ hp htp hyz htz hzd
  have hpb : p ≠ b := fun h => hc.no_six_colour ⟨φ.restoreEdge b hb (h ▸ hp)⟩
  have hbd : b ≠ d := fun h => hb S.legT h.symm
  have hcd : φ.colour S.legS ≠ d := φ.proper S.legS S.legT S.st
  have hcp : φ.colour S.legS ≠ p := fun h => (mem_filter.mp (S.legS_common hc φ)).2.2 (h.symm ▸ hp)
  let ψ := φ.kempeSwap p d y
  have hb' := missing_swap_fixed_colour φ p d b y w hpb.symm hbd hb
  have hf' := (six_quartic_swap_edge_fixed φ p d y f (hf.trans_ne hpb.symm) (hf.trans_ne hbd)).trans hf
  have hg' := six_quartic_swap_edge_fixed φ p d y g (hg.trans_ne hcp) (hg.trans_ne hcd)
  have hs' := six_quartic_swap_edge_fixed φ p d y S.legS hcp hcd
  have hdy : ψ.Missing y d := (φ.missing_kempeSwap p d d y y SimpleGraph.Reachable.rfl).2
    (by rw [Equiv.swap_apply_right]; exact hp)
  exact S.match_no_shared_y hc hwu hwz hyz hz ψ hb' f g hf' (hg'.trans (hg.trans hs'.symm)) hdy
    ((φ.missing_kempeSwap_of_not_reachable p d d y s hsepS).2 hsd)
    ((φ.missing_kempeSwap_of_not_reachable p d d y z hsepZ).2 hzd)

theorem match_no_shared_other (hc : SixCritical G)
    {u z : V} (hwu : w ≠ u) (hwz : w ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) {b : Fin 6}
    (hb : φ.Missing w b)
    (f : (FanRoot G w y).Adj y u) (g : (FanRoot G w y).Adj u z)
    (hf : φ.colour f = b) (hg : φ.colour g = φ.colour S.legS)
    (hsd : φ.Missing s (φ.colour S.legT)) (hzd : φ.Missing z (φ.colour S.legT)) : False := by
  classical
  by_cases he : ∃ p, φ.Missing y p ∧ φ.Missing t p
  · obtain ⟨p,hp,htp⟩ := he
    exact S.match_no_shared_other_prepared hc hwu hwz hyz hz φ hb f g hf hg hsd hzd hp htp
  obtain ⟨m,hm,hmn⟩ := S.low_missing_avoiding S.legT.ne (fanRoot_spoke_iff.mp S.legT).2.symm S.dt φ {φ.colour S.legS} (by simp)
  have htb : φ.Missing t b := by
    rcases S.colour_cases hc φ hb m with h | h | h | h
    · exact h ▸ hm
    · exact False.elim (hmn (by simp [h]))
    · exact False.elim (hm S.legT.symm ((φ.symmetric S.legT.symm).trans h.symm))
    · exact False.elim (he ⟨m,h,hm⟩)
  obtain ⟨p,hp,_⟩ := S.y_missing_avoiding φ ∅ (by simp)
  obtain ⟨ψ,hx,hy,hstar,he',hm',_,htp⟩ :=
    r46c_generic_exterior_swap hc.no_six_colour S.edge S.legT.ne.symm (fanRoot_spoke_iff.mp S.legT).2 φ hb hp (.inl htb)
  have hcb : φ.colour S.legS ≠ b := hb S.legS
  have hdb : φ.colour S.legT ≠ b := hb S.legT
  have hcp : φ.colour S.legS ≠ p := fun h => (mem_filter.mp (S.legS_common hc φ)).2.2 (h.symm ▸ hp)
  have hdp : φ.colour S.legT ≠ p := fun h => (mem_filter.mp (S.legT_common hc φ)).2.2 (h.symm ▸ hp)
  have hcs := he' S.legS hcb hcp
  have hds := he' S.legT hdb hdp
  exact S.match_no_shared_other_prepared hc hwu hwz hyz hz ψ ((hx b).2 hb) f g
    ((hstar f).trans hf) ((he' g (hg.trans_ne hcb) (hg.trans_ne hcp)).trans (hg.trans hcs.symm))
    (hds.symm ▸ hm' hdb hdp hsd) (hds.symm ▸ hm' hdb hdp hzd) ((hy p).2 hp) (htp.2 htb)

theorem match_no_shared_missing (hc : SixCritical G)
    {u z : V} (hwu : w ≠ u) (hwz : w ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) {b m : Fin 6}
    (hb : φ.Missing w b)
    (f : (FanRoot G w y).Adj y u) (g : (FanRoot G w y).Adj u z)
    (hf : φ.colour f = b) (hg : φ.colour g = φ.colour S.legS)
    (hsm : φ.Missing s m) (hzm : φ.Missing z m) : False := by
  rcases S.colour_cases hc φ hb m with h | h | h | h
  · exact S.match_no_shared_beta hc hwu hwz hyz hz φ hb f g hf hg (h ▸ hsm) (h ▸ hzm)
  · exact hsm S.legS.symm ((φ.symmetric S.legS.symm).trans h.symm)
  · exact S.match_no_shared_other hc hwu hwz hyz hz φ hb f g hf hg (h ▸ hsm) (h ▸ hzm)
  · exact S.match_no_shared_y hc hwu hwz hyz hz φ hb f g hf hg h hsm hzm

end SixQuarticSaturation


namespace SixQuarticSaturation
variable {w y s t : V} (S : SixQuarticSaturation G w y s t)
include S

theorem match_prepare_beta (hc : SixCritical G)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) {b : Fin 6}
    (hb : φ.Missing w b)
    {u z : V} (f : (FanRoot G w y).Adj y u) (g : (FanRoot G w y).Adj u z)
    (hf : φ.colour f = b) (hg : φ.colour g = φ.colour S.legS) :
    ∃ ψ : ProperEdgeColouring (FanRoot G w y) 6,
      ψ.Missing w b ∧ ψ.colour f = b ∧ ψ.colour g = ψ.colour S.legS ∧ ψ.Missing s b := by
  classical
  by_cases hsb : φ.Missing s b
  · exact ⟨φ,hb,hf,hg,hsb⟩
  obtain ⟨p,hp,hpn⟩ := S.low_missing_avoiding S.legS.ne (fanRoot_spoke_iff.mp S.legS).2.symm S.ds φ {φ.colour S.legT} (by simp)
  have hpy : φ.Missing y p := by
    rcases S.colour_cases hc φ hb p with h | h | h | h
    · exact False.elim (hsb (h ▸ hp))
    · exact False.elim (hp S.legS.symm ((φ.symmetric S.legS.symm).trans h.symm))
    · exact False.elim (hpn (by simp [h]))
    · exact h
  obtain ⟨ψ,hx,_,hs,he,_,hsb',_⟩ :=
    r46c_generic_exterior_swap hc.no_six_colour S.edge S.legS.ne.symm (fanRoot_spoke_iff.mp S.legS).2 φ hb hpy (.inr hp)
  have hcb : φ.colour S.legS ≠ b := hb S.legS
  have hcp : φ.colour S.legS ≠ p := fun h => (mem_filter.mp (S.legS_common hc φ)).2.2 (h.symm ▸ hpy)
  exact ⟨ψ,(hx b).2 hb,(hs f).trans hf,
    (he g (hg.trans_ne hcb) (hg.trans_ne hcp)).trans (hg.trans (he S.legS hcb hcp).symm),hsb'.2 hp⟩

theorem match_prepare_y (hc : SixCritical G)
    {u z : V} (hwu : w ≠ u) (hwz : w ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) {b : Fin 6}
    (hb : φ.Missing w b)
    (f : (FanRoot G w y).Adj y u) (g : (FanRoot G w y).Adj u z)
    (hf : φ.colour f = b) (hg : φ.colour g = φ.colour S.legS)
    (hsb : φ.Missing s b) :
    ∃ ψ : ProperEdgeColouring (FanRoot G w y) 6, ∃ p,
      ψ.Missing w b ∧ ψ.colour f = b ∧ ψ.colour g = ψ.colour S.legS ∧ ψ.Missing s b ∧
      ψ.Missing y p ∧ ψ.Missing s p := by
  classical
  by_cases he : ∃ p, φ.Missing y p ∧ φ.Missing s p
  · obtain ⟨p,hp,hps⟩ := he
    exact ⟨φ,p,hb,hf,hg,hsb,hp,hps⟩
  let c := φ.colour S.legS
  let d := φ.colour S.legT
  have hsd : φ.Missing s d := by
    obtain ⟨m,hm,hmn⟩ := S.low_missing_avoiding S.legS.ne (fanRoot_spoke_iff.mp S.legS).2.symm S.ds φ {b} (by simp)
    rcases S.colour_cases hc φ hb m with h | h | h | h
    · exact False.elim (hmn (by simp [h]))
    · exact False.elim (hm S.legS.symm ((φ.symmetric S.legS.symm).trans h.symm))
    · change φ.Missing s (φ.colour S.legT)
      rw [← h]
      exact hm
    · exact False.elim (he ⟨m,h,hm⟩)
  obtain ⟨p,hpz,_⟩ := S.low_missing_avoiding hwz hyz hz φ ∅ (by simp)
  have hp : φ.Missing y p := by
    rcases S.colour_cases hc φ hb p with h | h | h | h
    · exact False.elim (S.match_no_shared_missing hc hwu hwz hyz hz φ hb f g hf hg hsb (h ▸ hpz))
    · exact False.elim (hpz g.symm ((φ.symmetric g.symm).trans (hg.trans h.symm)))
    · exact False.elim (S.match_no_shared_missing hc hwu hwz hyz hz φ hb f g hf hg hsd (by change φ.Missing z (φ.colour S.legT); rw [← h]; exact hpz))
    · exact h
  have hps : ¬ φ.Missing s p := fun h => he ⟨p,hp,h⟩
  have hzd : ¬ φ.Missing z d := fun h => S.match_no_shared_missing hc hwu hwz hyz hz φ hb f g hf hg hsd h
  have hpb : p ≠ b := fun h => hc.no_six_colour ⟨φ.restoreEdge b hb (h ▸ hp)⟩
  have hbd : b ≠ d := fun h => hb S.legT h.symm
  have hcp : c ≠ p := by
    intro h
    apply (mem_filter.mp (S.legS_common hc φ)).2.2
    change φ.Missing y c
    rw [h]
    exact hp
  have hcd : c ≠ d := φ.proper S.legS S.legT S.st
  have hsz : s ≠ z := by
    intro h
    subst z
    exact φ.proper S.legS.symm g.symm hwu
      ((φ.symmetric S.legS.symm).trans (hg.symm.trans (φ.symmetric g.symm).symm))
  have hL := S.common_root_link hc φ hp (S.legT_common hc φ)
  by_cases hr : (φ.twoColour p d).Reachable y s
  · have hsep := φ.three_kempe_ends_separate (fanRoot_spoke_iff.mp S.legS).2.symm hyz hsz
        (NearOrbit.endpoint_of_missing_present φ hp (mem_filter.mp (S.legT_common hc φ)).2.2)
        (NearOrbit.endpoint_of_present_missing φ hps hsd)
        (NearOrbit.endpoint_of_missing_present φ hpz hzd) hr
    let ψ := φ.kempeSwap p d z
    have hzw : ¬ (φ.twoColour p d).Reachable z w := fun h => hsep (hL.trans h.symm)
    have hzs : ¬ (φ.twoColour p d).Reachable z s := fun h => hsep (hr.trans h.symm)
    have hdt := φ.kempeSwap_colour_of_not_reachable p d S.legT hzw
    have hcs := six_quartic_swap_edge_fixed φ p d z S.legS hcp hcd
    have hg' := six_quartic_swap_edge_fixed φ p d z g (hg.trans_ne hcp) (hg.trans_ne hcd)
    have hf' := (six_quartic_swap_edge_fixed φ p d z f (hf.trans_ne hpb.symm) (hf.trans_ne hbd)).trans hf
    have hb' := missing_swap_fixed_colour φ p d b z w hpb.symm hbd hb
    have hzd' : ψ.Missing z d := (φ.missing_kempeSwap p d d z z SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hpz)
    exact False.elim (S.match_no_shared_missing hc hwu hwz hyz hz ψ hb' f g hf'
      (hg'.trans (hg.trans hcs.symm))
      ((φ.missing_kempeSwap_of_not_reachable p d d z s hzs).2 hsd) hzd')
  · let ψ := φ.kempeSwap p d s
    have hsw : ¬ (φ.twoColour p d).Reachable s w := fun h => hr (hL.trans h.symm)
    have hcs := six_quartic_swap_edge_fixed φ p d s S.legS hcp hcd
    have hg' := six_quartic_swap_edge_fixed φ p d s g (hg.trans_ne hcp) (hg.trans_ne hcd)
    have hf' := (six_quartic_swap_edge_fixed φ p d s f (hf.trans_ne hpb.symm) (hf.trans_ne hbd)).trans hf
    exact ⟨ψ,p,missing_swap_fixed_colour φ p d b s w hpb.symm hbd hb,hf',
      hg'.trans (hg.trans hcs.symm),missing_swap_fixed_colour φ p d b s s hpb.symm hbd hsb,
      (φ.missing_kempeSwap_of_not_reachable p d p s y (fun h => hr h.symm)).2 hp,
      (φ.missing_kempeSwap p d p s s SimpleGraph.Reachable.rfl).2 (by rw [Equiv.swap_apply_left]; exact hsd)⟩

end SixQuarticSaturation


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


namespace SixQuarticSaturation
variable {w y s t : V} (S : SixQuarticSaturation G w y s t)
include S

/-- A common stem can be made retained by recolouring the corresponding
low leg at the saturated full root. The actual root graph never changes. -/
theorem r39c_common_stem_can_be_retained (hc : SixCritical G)
    (φ : ProperEdgeColouring (FanRoot G w y) 6)
    {u : V} (f : (FanRoot G w y).Adj y u)
    (hf : φ.colour f = φ.colour S.legS) :
    ∃ ψ : ProperEdgeColouring (FanRoot G w y) 6,
      ψ.colour f ∉ commonPresent ψ := by
  classical
  obtain ⟨b,hb⟩ := S.root_missing_singleton φ
  have hwb : φ.Missing w b := by
    have h : b ∈ φ.retainedMissing univ w := by rw [hb]; simp
    exact (mem_filter.mp h).2
  have hsy := (fanRoot_spoke_iff.mp S.legS).2
  have hys : y ≠ s := hsy.symm
  have hnormal : ∃ ρ : ProperEdgeColouring (FanRoot G w y) 6,
      ρ.Missing w b ∧ ρ.Missing s b ∧ ρ.colour f = ρ.colour S.legS := by
    by_cases hsb : φ.Missing s b
    · exact ⟨φ,hwb,hsb,hf⟩
    obtain ⟨p,hps,hpn⟩ := S.low_missing_avoiding S.legS.ne hys S.ds φ
      {φ.colour S.legT} (by simp)
    have hpy : φ.Missing y p := by
      rcases S.colour_cases hc φ hwb p with h | h | h | h
      · exact False.elim (hsb (h ▸ hps))
      · exact False.elim (hps S.legS.symm ((φ.symmetric S.legS.symm).trans h.symm))
      · exact False.elim (hpn (by simp [h]))
      · exact h
    obtain ⟨hsw,hsy'⟩ := r46c_generic_exterior_separation hc.no_six_colour S.edge φ
      S.legS.ne.symm hsy hwb hpy (.inr hps)
    let ρ := φ.kempeSwap b p s
    have hwb' : ρ.Missing w b :=
      (φ.missing_kempeSwap_of_not_reachable b p b s w hsw).2 hwb
    have hsb' : ρ.Missing s b :=
      (φ.missing_kempeSwap b p b s s SimpleGraph.Reachable.rfl).2
        (by rw [Equiv.swap_apply_left]; exact hps)
    have hf' : ρ.colour f = φ.colour f :=
      φ.kempeSwap_colour_of_not_reachable b p f hsy'
    have hleg' : ρ.colour S.legS = φ.colour S.legS :=
      φ.kempeSwap_colour_of_not_reachable b p S.legS hsw
    exact ⟨ρ,hwb',hsb',hf'.trans (hf.trans hleg'.symm)⟩
  obtain ⟨ρ,hw,hs,hfρ⟩ := hnormal
  have hfne := quartic_pair_ne S.edge.ne.symm hys (v := u)
  obtain ⟨ψ,_,hkeep,_,hwc,_⟩ := r46c_generic_recolour ρ S.legS hw hs
  have hcol := (hkeep f hfne).trans hfρ
  exact ⟨ψ,fun h => (mem_filter.mp h).2.1 (hcol.symm ▸ hwc)⟩

/-- Each physical stem may be made retained in some genuine root table. -/
theorem r39c_stem_can_be_retained (hc : SixCritical G)
    (φ : ProperEdgeColouring (FanRoot G w y) 6)
    {u : V} (f : (FanRoot G w y).Adj y u) :
    ∃ ψ : ProperEdgeColouring (FanRoot G w y) 6,
      ψ.colour f ∉ commonPresent ψ := by
  classical
  by_cases h : φ.colour f ∈ commonPresent φ
  · rw [S.common_pair hc φ] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with h | h
    · exact S.r39c_common_stem_can_be_retained hc φ f h
    · exact S.flip.r39c_common_stem_can_be_retained hc φ f h
  · exact ⟨φ,h⟩

end SixQuarticSaturation

/-- All other full neighbours of a quartic with a saturated full
support have no other neighbour of degree at most four. -/
theorem six_quartic_saturated_private (hc : SixCritical G)
    {w y s t u z : V} (S : SixQuarticSaturation G w y s t)
    (eyu : G.Adj y u) (hu : G.degree u = 6) (huw : u ≠ w)
    (euz : G.Adj u z) (hzy : z ≠ y) (hz : G.degree z ≤ 4) : False := by
  classical
  have hwz : w ≠ z := by intro h; rw [← h,S.dw] at hz; omega
  obtain ⟨φ⟩ := hc.edge_deletion_six_colour S.edge
  have f : (FanRoot G w y).Adj y u :=
    (fanRoot_adj_of_ne eyu.symm huw eyu.ne.symm).symm
  have g : (FanRoot G w y).Adj u z := fanRoot_adj_of_ne euz huw eyu.ne.symm
  obtain ⟨ψ,hfr⟩ := S.r39c_stem_can_be_retained hc φ f
  exact S.retained_full_no_low_leg hc huw.symm hu hwz hzy.symm hz ψ f g hfr


end Main7A2.Lean2Equality.Physical
#print axioms Main7A2.Lean2Equality.Physical.SixQuarticSaturation.legS_common
#print axioms Main7A2.Lean2Equality.Physical.SixQuarticSaturation.retained_leg_common
#print axioms Main7A2.Lean2Equality.Physical.SixQuarticSaturation.retained_full_no_low_leg
#print axioms Main7A2.Lean2Equality.Physical.six_quartic_saturated_private
