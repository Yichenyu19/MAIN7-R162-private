import Main7A2.AuditR58BZeroFive
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def NoPrivateFiveAt (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) : Prop :=
  ∀ w ∈ fullNeighbours G y, lowHits G w ≠ {y}

theorem three_six_protected_private_exists (hc : SevenCritical G)
    {x y s t : V} (R : TwoSixRoot G x y s t) (T : TwoSixTable R) :
    ¬ NoPrivateFiveAt G y := by
  classical
  intro hn
  have hf := five_full_count_ge_two_R41 hc R.dy
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (fullNeighbours G y).card by omega)
  obtain ⟨e,h7⟩ := (mem_fullNeighbours G y w).1 hw
  have hwx : w ≠ x := by intro h; rw [h,R.dx] at h7; omega
  have f := (fanRoot_adj_of_ne e.symm hwx e.ne.symm).symm
  exact hn w hw (T.support_private hc f h7)

theorem noPrivate_six_stem_common (hc : SevenCritical G)
    {x y s t : V} (R : TwoSixRoot G x y s t)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hu : NoPrivateFiveAt G y) : φ.colour R.stemS ∈ commonPresent φ := by
  classical
  by_contra hs
  have ht : φ.colour R.stemT ∈ commonPresent φ := by
    by_contra hn
    exact three_six_protected_private_exists hc R ⟨φ,hs,hn⟩ hu
  obtain ⟨a,ha⟩ := six_missing_singleton R.edge R.ds R.sx R.stemS.ne.symm φ
  have hsa : φ.Missing s a := by
    have h : a ∈ φ.retainedMissing univ s := by rw [ha]; simp
    exact (mem_filter.mp h).2
  have haR := five_six_retained_six_missing hc R.edge R.dx R.dy R.ds R.sx φ R.stemS hs hsa
  have hab : a ≠ φ.colour R.stemT := by
    intro h
    obtain ⟨R',⟨T⟩⟩ := five_six_migrate_protected hc R φ hs (h ▸ hsa)
    exact three_six_protected_private_exists hc R' T hu
  have hxcount := φ.degree_add_fanMissing R.edge x
  simp only [R.dx,true_or,ite_true] at hxcount
  obtain ⟨m,hm,hmn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({φ.colour R.stemS} : Finset (Fin 7)).card <
      (φ.retainedMissing univ x).card by simp; omega)
  have hmx := (mem_filter.mp hm).2
  have hms : m ≠ φ.colour R.stemS := by simpa using hmn
  have hmy : ¬ φ.Missing y m := fun h => hc.no_seven_colour ⟨φ.restoreEdge m hmx h⟩
  obtain ⟨w,f,hfm⟩ := φ.exists_colour_of_not_missing hmy
  have hxw : x ≠ w := by
    intro h
    subst w
    exact (fanRoot_adj_iff.mp f).2 (Sym2.eq_swap (a := y) (b := x))
  have hws : w ≠ s := by intro h; subst w; exact hms hfm.symm
  have hwt : w ≠ t := by
    intro h; subst w
    exact (mem_filter.mp ht).2.1 (hfm.symm ▸ hmx)
  have hw7 : G.degree w = 7 := by
    let F := fullNeighbours G y
    have hF : 2 ≤ F.card := five_full_count_ge_two_R41 hc R.dy
    have hsub : F ∪ ({x,s,t} : Finset V) ⊆ G.neighborFinset y := by
      intro v hv
      rcases mem_union.mp hv with hv | hv
      · exact (G.mem_neighborFinset y v).2 ((mem_fullNeighbours G y v).1 hv).1
      · simp only [mem_insert,mem_singleton] at hv
        rcases hv with h | h | h
        · simpa only [h] using (G.mem_neighborFinset y x).2 R.edge.symm
        · simpa only [h] using (G.mem_neighborFinset y s).2 (fanRoot_adj_iff.mp R.stemS).1
        · simpa only [h] using (G.mem_neighborFinset y t).2 (fanRoot_adj_iff.mp R.stemT).1
    have hd : Disjoint F ({x,s,t} : Finset V) := by
      apply disjoint_left.mpr
      intro v hv hn
      have h7 := ((mem_fullNeighbours G y v).1 hv).2
      simp only [mem_insert,mem_singleton] at hn
      rcases hn with rfl | rfl | rfl
      · have h := R.dx; omega
      · have h := R.ds; omega
      · have h := R.dt; omega
    have h3 : ({x,s,t} : Finset V).card = 3 := by
      simp [R.sx.symm,R.tx.symm,R.st]
    have hcN := card_le_card hsub
    rw [card_union_of_disjoint hd,h3,SimpleGraph.card_neighborFinset_eq_degree,R.dy] at hcN
    have he := eq_of_subset_of_card_le hsub (by
      rw [card_union_of_disjoint hd,h3,SimpleGraph.card_neighborFinset_eq_degree,R.dy]
      omega)
    have hmem : w ∈ F ∪ ({x,s,t} : Finset V) := by
      rw [he]
      exact (G.mem_neighborFinset y w).2 (fanRoot_adj_iff.mp f).1
    rcases mem_union.mp hmem with h | h
    · exact ((mem_fullNeighbours G y w).1 h).2
    · simp only [mem_insert,mem_singleton] at h
      exact False.elim (h.elim hxw.symm (fun h => h.elim hws hwt))
  have hf : φ.colour f ∉ commonPresent φ := fun h => (mem_filter.mp h).2.1 (hfm.symm ▸ hmx)
  apply hu w ((mem_fullNeighbours G y w).2 ⟨(fanRoot_adj_iff.mp f).1,hw7⟩)
  ext z
  rw [mem_singleton]
  constructor
  · intro hz
    obtain ⟨ewz,hz5⟩ := (mem_lowHits G w z).1 hz
    by_contra hzy
    have hxz : x ≠ z := by intro h; rw [← h,R.dx] at hz5; omega
    have g := fanRoot_adj_of_ne ewz hxw.symm f.ne.symm
    have hgR := five_six_one_retained_six_no_double_arm hc R.edge R.dx R.dy
      hxw hxz (Ne.symm hzy) hz5 R.ds R.sx φ f g R.stemS hf hs
    have hga := five_six_one_retained_leg_ne hc R.edge R.dx R.dy
      hxw hxz (Ne.symm hzy) hz5 R.ds R.sx φ f g R.stemS hf hs hsa
    have hcard := commonPresent_card hc R.edge φ
    rw [R.dx,R.dy] at hcard
    have h1 : ((commonPresent φ).erase a).card ≤ 1 := by rw [card_erase_of_mem haR]; omega
    have hg : φ.colour g = φ.colour R.stemT :=
      card_le_one.mp h1 _ (mem_erase.mpr ⟨hga,hgR⟩) _ (mem_erase.mpr ⟨hab.symm,ht⟩)
    exact five_six_common_leaf_no_remote_leg hc R hxw hxz (Ne.symm hzy) hz5 φ f g hf hs hg
  · intro h
    subst z
    exact (mem_lowHits G w y).2 ⟨(fanRoot_adj_iff.mp f).1.symm,by rw [R.dy]⟩

theorem noPrivate_six_common_palette (hc : SevenCritical G)
    {x y s t : V} (R : TwoSixRoot G x y s t)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hu : NoPrivateFiveAt G y) :
    commonPresent φ = {φ.colour R.stemS,φ.colour R.stemT} := by
  classical
  have hs := noPrivate_six_stem_common hc R φ hu
  have ht := noPrivate_six_stem_common hc R.flip φ hu
  have hne := φ.proper R.stemS R.stemT R.st
  have hcard := commonPresent_card hc R.edge φ
  rw [R.dx,R.dy] at hcard
  symm
  apply eq_of_subset_of_card_le
  · intro c h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl
    · exact hs
    · exact ht
  · rw [card_pair hne]
    omega

/-- Every missing colour at the six root locks to either common
stem in the unpaid branch, by R50, without any extra leaf premise. -/
theorem noPrivate_both_common_root_link (hc : SevenCritical G)
    {x y s t : V} (R : TwoSixRoot G x y s t)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hu : NoPrivateFiveAt G y) {m : Fin 7} (hm : φ.Missing x m) :
    (φ.twoColour m (φ.colour R.stemS)).Reachable x y := by
  classical
  by_contra hn
  let a := φ.colour R.stemS
  let ψ := φ.kempeSwap m a x
  have hxa : ψ.Missing x a :=
    (φ.missing_kempeSwap m a a x x SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hm)
  have hcol : ψ.colour R.stemS = a :=
    φ.kempeSwap_colour_of_not_reachable m a R.stemS hn
  exact (mem_filter.mp (noPrivate_six_stem_common hc R ψ hu)).2.1
    (hcol.symm ▸ hxa)


end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.three_six_protected_private_exists
#print axioms Main7A2.AuditSpecial.noPrivate_six_stem_common
#print axioms Main7A2.AuditSpecial.noPrivate_six_common_palette
#print axioms Main7A2.AuditSpecial.noPrivate_both_common_root_link
