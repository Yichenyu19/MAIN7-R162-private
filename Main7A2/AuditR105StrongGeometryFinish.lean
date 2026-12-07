import Main7A2.AuditR105StrongSixTerminal
import Main7A2.R49CCommonNeighbourBound
open Main7 Finset Main7.ProperEdgeColouring Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ResidualArms
open MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y h q w v z u : V} (P : ResidualArms G x y h q w v z u)
include P

theorem no_double_at_mark (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {a : V} (ha : a = x ∨ a = h) {b : V} (hb : b ∈ DoubleFull G) :
    ¬ G.Adj a b := by
  classical
  have da : G.degree a = 6 := by rcases ha with he | he; rw [he,P.root.dx]; rw [he,P.root.dh]
  have e : G.Adj a y := by
    rcases ha with he | he
    · rw [he]; exact P.root.edge
    · rw [he]; exact P.root.eh.symm
  have hm : a ∈ MarkedSix G := mem_filter.mpr ⟨(mem_degreeClass G a 6).2 da,y,P.root.dy,e⟩
  have ⟨hL,hF,_,_⟩ := P.six_degree_data hc hS ha
  have hM := marked_row hc hm
  rw [hL,hF] at hM
  have hp := P.pure_neighbour_bound hc hS ha
  obtain ⟨hZ,_,_,_⟩ := P.equality_profile hc hS
  rw [hZ,card_empty] at hp
  intro eb
  have hpos := card_pos.mpr (show ((DoubleFull G).filter (G.Adj a)).Nonempty from
    ⟨b,mem_filter.mpr ⟨hb,eb⟩⟩)
  rw [r35c_neighboursIn_card] at hM
  omega

theorem double_full_five (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {b : V} (hb : b ∈ DoubleFull G) : (fullNeighbours G b).card = 5 := by
  classical
  have hW := P.r105_only_two_sixes hc hS
  have h6 : neighboursIn G (degreeClass G 6) b = 0 := by
    rw [r35c_neighboursIn_card,hW]
    have he : ({x,h}:Finset V).filter (G.Adj b) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ha,ea⟩ := mem_filter.mp ha
      simp only [mem_insert,mem_singleton] at ha
      exact P.no_double_at_mark hc hS ha hb ea.symm
    simp [he]
  have db := (mem_degreeClass G b 7).1 (mem_filter.mp hb).1
  have hd := (r97_double_exact hc hS hb).1
  have hs := lowHits_split (G := G) b
  have h := four_class_degree hc b
  rw [db,h6] at h
  rw [hd] at hs
  have he : (degreeClass G 7).filter (G.Adj b) = fullNeighbours G b := by
    ext a
    simp [mem_fullNeighbours,mem_degreeClass,and_comm]
  rw [r35c_neighboursIn_card (G := G) (degreeClass G 7) b,he] at h
  omega

theorem shared_independent (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {a b : V} (ha : a ∈ DoubleFull G) (hb : b ∈ DoubleFull G) :
    ¬ G.Adj a b := by
  classical
  intro eab
  obtain ⟨hz,hu,hzu⟩ := P.quartic_ends hc
  have haI : a ∈ fullNeighbours G z ∩ fullNeighbours G u := by rw [P.common_quartic_rows hc hS]; exact ha
  have hbI : b ∈ fullNeighbours G z ∩ fullNeighbours G u := by rw [P.common_quartic_rows hc hS]; exact hb
  obtain ⟨eza,da⟩ := (mem_fullNeighbours G z a).1 (mem_inter.mp haI).1
  have eua := ((mem_fullNeighbours G u a).1 (mem_inter.mp haI).2).1
  let A := fullNeighbours G a
  let Z := fullNeighbours G z
  let U := fullNeighbours G u
  let F := degreeClass G 7
  have hB (s : V) : A ∩ fullNeighbours G s ⊆ G.neighborFinset a ∩ G.neighborFinset s := by
    intro t ht
    obtain ⟨hta,hts⟩ := mem_inter.mp ht
    exact mem_inter.mpr ⟨(G.mem_neighborFinset a t).2 ((mem_fullNeighbours G a t).1 hta).1,
      (G.mem_neighborFinset s t).2 ((mem_fullNeighbours G s t).1 hts).1⟩
  have hZ : (A ∩ Z).card ≤ 2 := (card_le_card (hB z)).trans
    (r49c_full_quartic_common_le_two hc eua.symm da hu eza.symm hzu.symm (by omega))
  have hU : (A ∩ U).card ≤ 2 := (card_le_card (hB u)).trans
    (r49c_full_quartic_common_le_two hc eza.symm da hz eua.symm hzu (by omega))
  have hbA : b ∈ A := (mem_fullNeighbours G a b).2 ⟨eab,((mem_fullNeighbours G z b).1 (mem_inter.mp hbI).1).2⟩
  have hi := card_pos.mpr (show ((A ∩ Z) ∩ (A ∩ U)).Nonempty from
    ⟨b,mem_inter.mpr ⟨mem_inter.mpr ⟨hbA,(mem_inter.mp hbI).1⟩,
      mem_inter.mpr ⟨hbA,(mem_inter.mp hbI).2⟩⟩⟩)
  have hsum := card_union_add_card_inter (A ∩ Z) (A ∩ U)
  have hsub : Z ∪ U ⊆ F := by
    intro t ht
    rcases mem_union.mp ht with ht | ht
    · exact (mem_degreeClass G t 7).2 ((mem_fullNeighbours G z t).1 ht).2
    · exact (mem_degreeClass G t 7).2 ((mem_fullNeighbours G u t).1 ht).2
  have hOut : (F \ (Z ∪ U)).card ≤ 1 := by
    rw [card_sdiff_of_subset hsub]
    have hh := P.full_count_seven hc hS
    have hh' := P.quartic_union_six hc hS
    change F.card ≤ 7 at hh
    change (Z ∪ U).card = 6 at hh'
    omega
  have hcover : A ⊆ (A ∩ Z) ∪ (A ∩ U) ∪ (F \ (Z ∪ U)) := by
    intro t ht
    by_cases hz' : t ∈ Z
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨ht,hz'⟩))
    by_cases hu' : t ∈ U
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨ht,hu'⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_degreeClass G t 7).2
      ((mem_fullNeighbours G a t).1 ht).2,by simp [hz',hu']⟩)
  have h1 := card_le_card hcover
  have h2 := card_union_le ((A ∩ Z) ∪ (A ∩ U)) (F \ (Z ∪ U))
  have hA : A.card = 5 := P.double_full_five hc hS ha
  omega

theorem double_sees_other_full (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {a b : V} (ha : a ∈ DoubleFull G) (hb : b ∈ DoubleFull G) (hab : a ≠ b)
    {t : V} (dt : G.degree t = 7) (hta : t ≠ a) (htb : t ≠ b) : G.Adj a t := by
  classical
  let F := degreeClass G 7
  have habF : ({a,b}:Finset V) ⊆ F := by
    intro c hc'
    simp only [mem_insert,mem_singleton] at hc'
    rcases hc' with he | he
    · rw [he]; exact (mem_filter.mp ha).1
    · rw [he]; exact (mem_filter.mp hb).1
  have hsub : fullNeighbours G a ⊆ F \ {a,b} := by
    intro c hc'
    obtain ⟨e,dc⟩ := (mem_fullNeighbours G a c).1 hc'
    refine mem_sdiff.mpr ⟨(mem_degreeClass G c 7).2 dc,?_⟩
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨e.ne.symm,fun he => P.shared_independent hc hS ha hb (he ▸ e)⟩
  have hcard : (F \ {a,b}).card ≤ 5 := by
    rw [card_sdiff_of_subset habF,card_pair hab]
    have hh := P.full_count_seven hc hS
    change F.card ≤ 7 at hh
    omega
  have he := eq_of_subset_of_card_le hsub (by rw [P.double_full_five hc hS ha]; exact hcard)
  exact ((mem_fullNeighbours G a t).1 (he.symm ▸ (mem_sdiff.mpr
    ⟨(mem_degreeClass G t 7).2 dt,by simp [hta,htb]⟩ : t ∈ F \ {a,b}))).1

theorem ordinary_two_strong_impossible (hc : SevenCritical G) (hS : defectSum G ≤ 2) : False := by
  classical
  obtain ⟨hz,hu,hzu⟩ := P.quartic_ends hc
  obtain ⟨_,_,_,hD⟩ := P.equality_profile hc hS
  obtain ⟨a,b,hab,hpair⟩ := card_eq_two.mp hD
  have ha : a ∈ DoubleFull G := by rw [hpair]; simp
  have hb : b ∈ DoubleFull G := by rw [hpair]; simp
  have haI : a ∈ fullNeighbours G z ∩ fullNeighbours G u := by rw [P.common_quartic_rows hc hS]; exact ha
  have hbI : b ∈ fullNeighbours G z ∩ fullNeighbours G u := by rw [P.common_quartic_rows hc hS]; exact hb
  obtain ⟨eza,da⟩ := (mem_fullNeighbours G z a).1 (mem_inter.mp haI).1
  obtain ⟨ezb,db⟩ := (mem_fullNeighbours G z b).1 (mem_inter.mp hbI).1
  have eua := ((mem_fullNeighbours G u a).1 (mem_inter.mp haI).2).1
  have eub := ((mem_fullNeighbours G u b).1 (mem_inter.mp hbI).2).1
  let B := fullNeighbours G u \ {a,b}
  have hsub : ({a,b}:Finset V) ⊆ fullNeighbours G u := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with he | he
    · rw [he]; exact (mem_inter.mp haI).2
    · rw [he]; exact (mem_inter.mp hbI).2
  have hBc : B.card = 2 := by
    dsimp [B]
    rw [card_sdiff_of_subset hsub,card_pair hab,r94_quartic_full_card hc hS hu]
  obtain ⟨c,d,hcd,hB⟩ := card_eq_two.mp hBc
  have hcB : c ∈ B := by rw [hB]; simp
  have hdB : d ∈ B := by rw [hB]; simp
  obtain ⟨euc,dc⟩ := (mem_fullNeighbours G u c).1 (mem_sdiff.mp hcB).1
  obtain ⟨eud,dd⟩ := (mem_fullNeighbours G u d).1 (mem_sdiff.mp hdB).1
  have hca : c ≠ a := fun he => (mem_sdiff.mp hcB).2 (by simp [he])
  have hcb : c ≠ b := fun he => (mem_sdiff.mp hcB).2 (by simp [he])
  have hda : d ≠ a := fun he => (mem_sdiff.mp hdB).2 (by simp [he])
  have hdb : d ≠ b := fun he => (mem_sdiff.mp hdB).2 (by simp [he])
  have hzc : z ≠ c := by intro he; rw [← he,hz] at dc; omega
  have hzd : z ≠ d := by intro he; rw [← he,hz] at dd; omega
  apply r49c_F_geometry_impossible hc eza.symm da hz hu db hzu hab hcd hzc hzd hcb.symm hdb.symm
    eua.symm ezb eub.symm
    (P.double_sees_other_full hc hS ha hb hab dc hca hcb) euc.symm
    (P.double_sees_other_full hc hS ha hb hab dd hda hdb) eud.symm
  intro r ezr hra hrb
  have dr := r51c_quartic_all_full G hc hS hz r ezr
  refine ⟨dr,P.double_sees_other_full hc hS ha hb hab dr hra hrb,
    (P.double_sees_other_full hc hS hb ha hab.symm dr hrb hra).symm,?_⟩
  intro eur
  have hrI : r ∈ fullNeighbours G z ∩ fullNeighbours G u :=
    mem_inter.mpr ⟨(mem_fullNeighbours G z r).2 ⟨ezr,dr⟩,(mem_fullNeighbours G u r).2 ⟨eur,dr⟩⟩
  rw [P.common_quartic_rows hc hS,hpair,mem_insert,mem_singleton] at hrI
  exact hrI.elim hra hrb

end Main7A2.AuditSpecial.ResidualArms
#print axioms Main7A2.AuditSpecial.ResidualArms.no_double_at_mark
#print axioms Main7A2.AuditSpecial.ResidualArms.double_full_five
#print axioms Main7A2.AuditSpecial.ResidualArms.shared_independent
#print axioms Main7A2.AuditSpecial.ResidualArms.double_sees_other_full
#print axioms Main7A2.AuditSpecial.ResidualArms.ordinary_two_strong_impossible
