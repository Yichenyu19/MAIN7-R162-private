import Main7A2.AuditR58BNoTwoFull
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def SmallFiveSupports (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) : Finset V :=
  (fullNeighbours G y).filter (fun w => (lowHits G w).card ≤ 2)

theorem five_six_migrated_support_small (hc : SevenCritical G)
    {x y s u : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hs : G.degree s = 6) (hsx : s ≠ x) (hu : G.degree u = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (l : (FanRoot G x y).Adj y s) (j : (FanRoot G x y).Adj y u)
    (hl : φ.colour l ∉ commonPresent φ) (ha : φ.Missing s (φ.colour j))
    : (lowHits G u).card ≤ 2 := by
  classical
  have hus : u ≠ s := by intro h; rw [h,hs] at hu; omega
  have hrev : FanRoot G x y = FanRoot G y x := by
    simp only [FanRoot,Sym2.eq_swap (a := x) (b := y)]
  let ρ : ProperEdgeColouring (FanRoot G y x) 7 := φ.restrict (le_of_eq hrev.symm)
  have f : (FanRoot G y x).Adj y s := hrev ▸ l
  have g : (FanRoot G y x).Adj y u := hrev ▸ j
  have hf : ρ.colour f = φ.colour l := rfl
  have hg : ρ.colour g = φ.colour j := rfl
  have hkx : φ.Missing x (φ.colour l) := by
    by_contra hn
    exact hl (mem_filter.mpr ⟨mem_univ _,hn,fun h => h l rfl⟩)
  have hρx : ρ.Missing x (ρ.colour f) := by
    intro v ed he
    exact hkx ((le_of_eq hrev.symm) ed) (he.trans hf)
  have hρs : ρ.Missing s (ρ.colour g) := by
    intro v ed he
    exact ha ((le_of_eq hrev.symm) ed) (he.trans hg)
  obtain ⟨ψ,_,hfill,hkeep⟩ := AuditMigration.migrate_two_spokes ρ e.symm f g hus hρx hρs
  have ex : (FanRoot G y s).Adj y x := fanRoot_spoke_iff.mpr ⟨e.symm,hsx.symm⟩
  have eu : (FanRoot G y s).Adj y u := fanRoot_spoke_iff.mpr ⟨(fanRoot_adj_iff.mp g).1,hus⟩
  have hrev' : FanRoot G y s = FanRoot G s y := by
    simp only [FanRoot,Sym2.eq_swap (a := y) (b := s)]
  let χ : ProperEdgeColouring (FanRoot G s y) 7 := ψ.restrict (le_of_eq hrev'.symm)
  have ex' : (FanRoot G s y).Adj y x := hrev' ▸ ex
  have eu' : (FanRoot G s y).Adj y u := hrev' ▸ eu
  have hx' : χ.Missing s (χ.colour ex') := by
    intro v ed he
    exact hfill ex ((le_of_eq hrev'.symm) ed) he
  have hu' : χ.Missing s (χ.colour eu') := by
    intro v ed he
    exact hkeep eu ((le_of_eq hrev'.symm) ed) he
  have hsu : s ≠ u := hus.symm
  exact five_six_one_retained_support_card hc (fanRoot_adj_iff.mp l).1.symm hs hy
    hsu eu'.ne hx hsx.symm χ eu' ex' (fun h => (mem_filter.mp h).2.1 hu')
    (fun h => (mem_filter.mp h).2.1 hx')


theorem five_two_six_retained_two_small (hc : SevenCritical G)
    {x y s : V} (R : TwoSixPaymentRoot G x y s)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hl : φ.colour R.stemS ∉ commonPresent φ) :
    2 ≤ (SmallFiveSupports G y).card := by
  classical
  have e := R.edge
  have hx := R.dx
  have hy := R.dy
  have hs := R.ds
  have hsx := R.sx
  have hcount := R.count
  let l := R.stemS
  change φ.colour l ∉ commonPresent φ at hl
  have hkx : φ.Missing x (φ.colour l) := by
    by_contra h
    exact hl (mem_filter.mpr ⟨mem_univ _,h,fun h' => h' l rfl⟩)
  have hxcount := φ.degree_add_fanMissing e x
  simp only [hx,true_or,ite_true] at hxcount
  obtain ⟨m,hm,hmn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({φ.colour l} : Finset (Fin 7)).card < (φ.retainedMissing univ x).card by simp; omega)
  have hmx := (mem_filter.mp hm).2
  have hmk : m ≠ φ.colour l := fun h => hmn (by simp [h])
  have hmy : ¬ φ.Missing y m := fun h => hc.no_seven_colour ⟨φ.restoreEdge m hmx h⟩
  obtain ⟨w,f,hfcol⟩ := φ.exists_colour_of_not_missing hmy
  have hwx : w ≠ x := by
    intro h
    subst w
    exact (fanRoot_adj_iff.mp f).2 (Sym2.eq_swap (a := y) (b := x))
  have hws : w ≠ s := by
    intro h
    subst w
    exact hmk hfcol.symm
  have hf : φ.colour f ∉ commonPresent φ := by
    rw [hfcol]
    exact fun h => (mem_filter.mp h).2.1 hmx
  obtain ⟨a,ha⟩ := six_missing_singleton e hs hsx l.ne.symm φ
  have hsa : φ.Missing s a := by
    have hm' : a ∈ φ.retainedMissing univ s := by rw [ha]; simp
    exact (mem_filter.mp hm').2
  have haR := five_six_retained_six_missing hc e hx hy hs hsx φ l hl hsa
  obtain ⟨u,j,hjcol⟩ := φ.exists_colour_of_not_missing (mem_filter.mp haR).2.2
  have hux : u ≠ x := by
    intro h
    subst u
    exact (fanRoot_adj_iff.mp j).2 (Sym2.eq_swap (a := y) (b := x))
  have hus : u ≠ s := by
    intro h
    subst u
    exact hsa j.symm ((φ.symmetric j.symm).trans hjcol)
  have hwu : w ≠ u := by
    intro h
    subst u
    exact hf (hjcol.symm ▸ haR)
  have allfull := five_two_six_other_full e (fanRoot_adj_iff.mp l).1 hx hy hs hsx hcount
  have hw := allfull w (fanRoot_adj_iff.mp f).1 hwx hws
  have hud := allfull u (fanRoot_adj_iff.mp j).1 hux hus

  have hwL := five_six_one_retained_support_card hc e hx hy hwx.symm f.ne hs hsx φ f l hf hl
  have huL := five_six_migrated_support_small hc e hx hy hs hsx hud φ l j hl (hjcol.symm ▸ hsa)
  have hsub : ({w,u} : Finset V) ⊆ SmallFiveSupports G y := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with h | h
    · subst v
      exact mem_filter.mpr ⟨(mem_fullNeighbours G y w).2 ⟨(fanRoot_adj_iff.mp f).1,hw⟩,hwL⟩
    · subst v
      exact mem_filter.mpr ⟨(mem_fullNeighbours G y u).2 ⟨(fanRoot_adj_iff.mp j).1,hud⟩,huL⟩
  have h := card_le_card hsub
  rwa [card_pair hwu] at h

theorem TwoSixPaymentRoot.small_common {x y s : V} (R : TwoSixPaymentRoot G x y s)
    (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hu : (SmallFiveSupports G y).card ≤ 1) : φ.colour R.stemS ∈ commonPresent φ := by
  by_contra hn
  have h := five_two_six_retained_two_small hc R φ hn
  omega

theorem TwoSixPaymentRoot.small_root_link {x y s : V} (R : TwoSixPaymentRoot G x y s)
    (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hu : (SmallFiveSupports G y).card ≤ 1) {m : Fin 7} (hm : φ.Missing x m) :
    (φ.twoColour m (φ.colour R.stemS)).Reachable x y := by
  classical
  by_contra hsep
  let a := φ.colour R.stemS
  let ψ := φ.kempeSwap m a x
  have hxa : ψ.Missing x a :=
    (φ.missing_kempeSwap m a a x x SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hm)
  have hcol : ψ.colour R.stemS = a :=
    φ.kempeSwap_colour_of_not_reachable m a R.stemS hsep
  exact (mem_filter.mp (R.small_common hc ψ hu)).2.1 (hcol.symm ▸ hxa)

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_migrated_support_small
#print axioms Main7A2.AuditSpecial.five_two_six_retained_two_small
#print axioms Main7A2.AuditSpecial.TwoSixPaymentRoot.small_common
#print axioms Main7A2.AuditSpecial.TwoSixPaymentRoot.small_root_link
