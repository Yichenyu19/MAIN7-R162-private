import Main7A2.AuditFiveSixDistinctMissing
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y s t : V}

structure TwoSixRoot (G : SimpleGraph V) [DecidableRel G.Adj] (x y s t : V) where
  edge : G.Adj x y
  dx : G.degree x = 6
  dy : G.degree y = 5
  ds : G.degree s = 6
  dt : G.degree t = 6
  sx : s ≠ x
  tx : t ≠ x
  st : s ≠ t
  stemS : (FanRoot G x y).Adj y s
  stemT : (FanRoot G x y).Adj y t

structure TwoSixTable (R : TwoSixRoot G x y s t) where
  col : ProperEdgeColouring (FanRoot G x y) 7
  keepS : col.colour R.stemS ∉ commonPresent col
  keepT : col.colour R.stemT ∉ commonPresent col

private theorem endpoint {P : SimpleGraph V} (φ : ProperEdgeColouring P 7)
    {v : V} {m γ : Fin 7} (hm : φ.Missing v m) (hg : ¬ φ.Missing v γ) :
    ∃! w, (φ.twoColour m γ).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing hg
  refine ⟨w,⟨e,.inr he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · exact (hm f hf).elim
  · by_contra hne
    exact φ.proper f e hne (hf.trans he.symm)


private theorem endpoint_second {P : SimpleGraph V} (φ : ProperEdgeColouring P 7)
    {v : V} {a b : Fin 7} (hm : φ.Missing v b) (hp : ¬ φ.Missing v a) :
    ∃! w, (φ.twoColour a b).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing hp
  refine ⟨w,⟨e,.inl he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · by_contra hn
    exact φ.proper f e hn (hf.trans he.symm)
  · exact (hm f hf).elim

namespace TwoSixTable
variable {R : TwoSixRoot G x y s t}

theorem common_covered (T : TwoSixTable R) (hc : SevenCritical G)
    {b : Fin 7} (hb : b ∈ commonPresent T.col) :
    T.col.Missing s b ∨ T.col.Missing t b := by
  classical
  obtain ⟨c,hcS⟩ := six_missing_singleton R.edge R.ds R.sx R.stemS.ne.symm T.col
  obtain ⟨d,hdT⟩ := six_missing_singleton R.edge R.dt R.tx R.stemT.ne.symm T.col
  have hcs : T.col.Missing s c := by
    have h : c ∈ T.col.retainedMissing univ s := by rw [hcS]; simp
    exact (mem_filter.mp h).2
  have hdt : T.col.Missing t d := by
    have h : d ∈ T.col.retainedMissing univ t := by rw [hdT]; simp
    exact (mem_filter.mp h).2
  have hcR := five_six_retained_six_missing hc R.edge R.dx R.dy R.ds R.sx T.col R.stemS T.keepS hcs
  have hdR := five_six_retained_six_missing hc R.edge R.dx R.dy R.dt R.tx T.col R.stemT T.keepT hdt
  have hcd : c ≠ d := by
    intro h
    subst d
    exact five_six_two_retained_six_distinct_missing hc R.edge R.dx R.dy R.ds R.dt
      R.sx R.tx R.st T.col R.stemS R.stemT T.keepS T.keepT c hcs hdt
  have hsub : ({c,d} : Finset (Fin 7)) ⊆ commonPresent T.col := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hcR
    · exact hdR
  have hcard := commonPresent_card hc R.edge T.col
  rw [R.dx,R.dy] at hcard
  have he : ({c,d} : Finset (Fin 7)) = commonPresent T.col :=
    eq_of_subset_of_card_le hsub (by rw [card_pair hcd]; omega)
  rw [← he] at hb
  simp only [mem_insert,mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact .inl hcs
  · exact .inr hdt

/-- Every cross-palette path from the five-side ends at a physical
six-neighbour. This covers all four present colours in one table. -/
theorem cross_link (T : TwoSixTable R) (hc : SevenCritical G)
    {a b : Fin 7} (ha : T.col.Missing y a) (hb : ¬ T.col.Missing y b) :
    ∃ r : V, (r = x ∨ r = s ∨ r = t) ∧ r ≠ y ∧
      T.col.Missing r b ∧ ¬ T.col.Missing r a ∧
      (T.col.twoColour a b).Reachable y r := by
  classical
  have hax : ¬ T.col.Missing x a := fun h => hc.no_seven_colour ⟨T.col.restoreEdge a h ha⟩
  by_cases hbx : T.col.Missing x b
  · refine ⟨x,.inl rfl,R.edge.ne,hbx,hax,?_⟩
    by_contra hn
    let ψ := T.col.kempeSwap a b y
    have hx' : ψ.Missing x b :=
      (T.col.missing_kempeSwap_of_not_reachable a b b y x hn).2 hbx
    have hy' : ψ.Missing y b :=
      (T.col.missing_kempeSwap a b b y y SimpleGraph.Reachable.rfl).2 (by
        rw [Equiv.swap_apply_right]; exact ha)
    exact hc.no_seven_colour ⟨ψ.restoreEdge b hx' hy'⟩
  · have hR : b ∈ commonPresent T.col := mem_filter.mpr ⟨mem_univ _,hbx,hb⟩
    have haR : a ∉ commonPresent T.col := fun h => (mem_filter.mp h).2.2 ha
    rcases T.common_covered hc hR with hs | ht
    · have hsa : ¬ T.col.Missing s a := fun h => haR
        (five_six_retained_six_missing hc R.edge R.dx R.dy R.ds R.sx T.col R.stemS T.keepS h)
      have h := five_six_retained_six_link hc R.edge R.dx R.dy R.ds R.sx
        T.col R.stemS T.keepS b a hs haR (ha R.stemS) (.inr rfl) ha
      exact ⟨s,.inr (.inl rfl),R.stemS.ne.symm,hs,hsa,h.symm⟩
    · have hta : ¬ T.col.Missing t a := fun h => haR
        (five_six_retained_six_missing hc R.edge R.dx R.dy R.dt R.tx T.col R.stemT T.keepT h)
      have h := five_six_retained_six_link hc R.edge R.dx R.dy R.dt R.tx
        T.col R.stemT T.keepT b a ht haR (ha R.stemT) (.inr rfl) ha
      exact ⟨t,.inr (.inr rfl),R.stemT.ne.symm,ht,hta,h.symm⟩

theorem cross_separated (T : TwoSixTable R) (hc : SevenCritical G)
    {a b : Fin 7} (ha : T.col.Missing y a) (hb : ¬ T.col.Missing y b)
    {z : V} (hzx : z ≠ x) (hzy : z ≠ y) (hzs : z ≠ s) (hzt : z ≠ t)
    (hz : (T.col.Missing z a ∧ ¬ T.col.Missing z b) ∨
      (T.col.Missing z b ∧ ¬ T.col.Missing z a)) :
    ¬ (T.col.twoColour a b).Reachable z y := by
  obtain ⟨r,hr,hry,hrb,hra,hlink⟩ := T.cross_link hc ha hb
  have hrz : r ≠ z := by
    rcases hr with rfl | rfl | rfl
    · exact hzx.symm
    · exact hzs.symm
    · exact hzt.symm
  have hez : ∃! w, (T.col.twoColour a b).Adj z w := by
    rcases hz with h | h
    · exact endpoint T.col h.1 h.2
    · exact endpoint_second T.col h.1 h.2
  have h := T.col.three_kempe_ends_separate hry.symm hzy.symm hrz
    (endpoint T.col ha hb) (endpoint_second T.col hrb hra) hez hlink
  exact fun hn => h hn.symm

/-- Exterior cross-colour swaps preserve the complete five-side
star and the two retained six-stems. The protected table is
therefore available again after every such swap. -/
theorem exterior_swap (T : TwoSixTable R) (hc : SevenCritical G)
    {a b : Fin 7} (ha : T.col.Missing y a) (hb : ¬ T.col.Missing y b)
    {z : V} (hzx : z ≠ x) (hzy : z ≠ y) (hzs : z ≠ s) (hzt : z ≠ t)
    (hz : (T.col.Missing z a ∧ ¬ T.col.Missing z b) ∨
      (T.col.Missing z b ∧ ¬ T.col.Missing z a)) :
    ∃ U : TwoSixTable R, U.col = T.col.kempeSwap a b z ∧
      (∀ c, U.col.Missing y c ↔ T.col.Missing y c) ∧
      (∀ w (ed : (FanRoot G x y).Adj y w), U.col.colour ed = T.col.colour ed) := by
  classical
  have hsep := T.cross_separated hc ha hb hzx hzy hzs hzt hz
  let ψ := T.col.kempeSwap a b z
  have hy' (c : Fin 7) : ψ.Missing y c ↔ T.col.Missing y c :=
    T.col.missing_kempeSwap_of_not_reachable a b c z y hsep
  have hcol (w : V) (ed : (FanRoot G x y).Adj y w) :
      ψ.colour ed = T.col.colour ed :=
    T.col.kempeSwap_colour_of_not_reachable a b ed hsep
  have hsub : commonPresent T.col ⊆ commonPresent ψ := by
    intro c h
    obtain ⟨_,hcx,hcy⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_univ _,?_,fun hn => hcy ((hy' c).1 hn)⟩
    intro hn
    by_cases hreach : (T.col.twoColour a b).Reachable z x
    · have hs := (T.col.missing_kempeSwap a b c z x hreach).1 hn
      have hca : c ≠ a := fun he => hcy (he.symm ▸ ha)
      by_cases hcb : c = b
      · subst c
        rw [Equiv.swap_apply_right] at hs
        exact hc.no_seven_colour ⟨T.col.restoreEdge a hs ha⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hca hcb] at hs
        exact hcx hs
    · exact hcx ((T.col.missing_kempeSwap_of_not_reachable a b c z x hreach).1 hn)
  have h1 := commonPresent_card hc R.edge T.col
  have h2 := commonPresent_card hc R.edge ψ
  have hR : commonPresent ψ = commonPresent T.col :=
    (eq_of_subset_of_card_le hsub (by omega)).symm
  let U : TwoSixTable R :=
    ⟨ψ,by rw [hcol s R.stemS,hR]; exact T.keepS,
       by rw [hcol t R.stemT,hR]; exact T.keepT⟩
  exact ⟨U,rfl,hy',hcol⟩

end TwoSixTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.TwoSixTable.common_covered
#print axioms Main7A2.AuditSpecial.TwoSixTable.cross_link
#print axioms Main7A2.AuditSpecial.TwoSixTable.cross_separated
#print axioms Main7A2.AuditSpecial.TwoSixTable.exterior_swap
