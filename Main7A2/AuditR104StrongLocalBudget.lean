import Main7A2.AuditR103StrongGeometry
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

theorem quartic_ends (hc : SevenCritical G) :
    G.degree z = 4 ∧ G.degree u = 4 ∧ z ≠ u := by
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour P.root.edge
  exact ⟨(P.partition hc φ).1,(P.partition hc φ).2.1,P.ends_ne hc φ⟩

theorem centre_full (hc : SevenCritical G) : fullNeighbours G y = {q,w,v} := by
  classical
  have hw7 := (P.root.arms w P.ew P.hwx P.hwh P.hwq).1
  have hv7 := (P.root.arms v P.ev P.hvx P.hvh P.hvq).1
  ext s
  constructor
  · intro hs
    obtain ⟨e,hd⟩ := (mem_fullNeighbours G y s).1 hs
    have hsx : s ≠ x := by intro he; rw [he,P.root.dx] at hd; omega
    have hsh : s ≠ h := by intro he; rw [he,P.root.dh] at hd; omega
    have hm : s ∈ (G.neighborFinset y).erase x := mem_erase.mpr ⟨hsx,(G.mem_neighborFinset y s).2 e⟩
    rw [P.physical_stems] at hm
    simp only [mem_insert,mem_singleton] at hm ⊢
    exact hm.resolve_left hsh
  · intro hs
    simp only [mem_insert,mem_singleton] at hs
    rcases hs with he | he | he
    · subst s; exact (mem_fullNeighbours G y q).2 ⟨P.root.eq,P.root.dq⟩
    · subst s; exact (mem_fullNeighbours G y w).2 ⟨P.ew,hw7⟩
    · subst s; exact (mem_fullNeighbours G y v).2 ⟨P.ev,hv7⟩

theorem centre_full_card (hc : SevenCritical G) : (fullNeighbours G y).card = 3 := by
  rw [P.centre_full hc]
  simp [P.hwq.symm,P.hvq.symm,P.hwv]

theorem strong_low_hits (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s t : V} (es : G.Adj y s) (ds : G.degree s = 7)
    (et : G.Adj s t) (dt : G.degree t = 4) (hty : t ≠ y) :
    lowHits G s = {t,y} := by
  classical
  have hsub : ({t,y}:Finset V) ⊆ lowHits G s := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with he | he
    · subst a; exact (mem_lowHits G s t).2 ⟨et,by omega⟩
    · subst a; exact (mem_lowHits G s y).2 ⟨es.symm,by rw [P.root.dy]⟩
  have hcap := r95_quartic_Q3_closed hc hS dt ((mem_fullNeighbours G t s).2 ⟨et.symm,ds⟩)
  apply (eq_of_subset_of_card_le hsub _).symm
  rw [card_pair hty]
  exact hcap

theorem arms_hits (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    lowHits G w = {z,y} ∧ lowHits G v = {u,y} := by
  obtain ⟨hz,hu,_⟩ := P.quartic_ends hc
  exact ⟨P.strong_low_hits hc hS P.ew (P.root.arms w P.ew P.hwx P.hwh P.hwq).1 P.ez hz P.hzy,
    P.strong_low_hits hc hS P.ev (P.root.arms v P.ev P.hvx P.hvh P.hvq).1 P.eu hu P.huy⟩

theorem centre_charge (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    clmzCharge G y = 1 := by
  classical
  have hF := P.centre_full hc
  have hcard := P.centre_full_card hc
  obtain ⟨hw,hv⟩ := P.arms_hits hc hS
  have hq := P.third_private hc
  have hrow (s : V) (hs : s ∈ fullNeighbours G y) : (lowHits G s).card ≤ 2 := by
    rw [hF] at hs
    simp only [mem_insert,mem_singleton] at hs
    rcases hs with he | he | he
    · subst s; simp [hq]
    · subst s; simp [hw,P.hzy]
    · subst s; simp [hv,P.huy]
  have hGood : GoodFiveSlots G y = fullNeighbours G y := by
    ext s
    constructor
    · exact fun hs => (mem_filter.mp hs).1
    · intro hs
      exact mem_filter.mpr ⟨hs,hrow s hs,by simp [r67_C_empty_low_excess hc hS]⟩
  have hMid : MidFiveSlots G y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    have h := (mem_filter.mp hs).2.1
    have h' := hrow s (mem_filter.mp hs).1
    omega
  have hPrivate : PNeighbours G y = {q} := by
    ext s
    constructor
    · intro hs
      obtain ⟨hsP,e⟩ := mem_filter.mp hs
      obtain ⟨_,ds,t,dt,hL⟩ := mem_filter.mp hsP
      have hsF := (mem_fullNeighbours G y s).2 ⟨e,ds⟩
      rw [hF] at hsF
      simp only [mem_insert,mem_singleton] at hsF
      rcases hsF with he | he | he
      · exact mem_singleton.mpr he
      · subst s
        have hh := congrArg Finset.card (hw.symm.trans hL)
        rw [card_pair P.hzy,card_singleton] at hh
        omega
      · subst s
        have hh := congrArg Finset.card (hv.symm.trans hL)
        rw [card_pair P.huy,card_singleton] at hh
        omega
    · intro hs
      have he := mem_singleton.mp hs
      subst s
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,P.root.dq,y,P.root.dy,hq⟩,P.root.eq⟩
  have hm := r43c_ordinary_five_identity hc hS P.root.dy
    (fun s e hd => r44c_no_tight45 G hc hS hd P.root.dy e.symm)
  rw [hGood,hMid,hPrivate,hcard] at hm
  norm_num at hm
  linarith

/-- A low neighbour of a full support of either six root belongs to
the three specified low vertices. This needs only R103, not the
ordinary excess assumption. -/
theorem six_support_hits (hc : SevenCritical G) {a s : V}
    (ha : a = x ∨ a = h) (es : G.Adj a s) (ds : G.degree s = 7) :
    lowHits G s ⊆ {y,z,u} := by
  classical
  have e : G.Adj y a := by
    rcases ha with he | he
    · rw [he]; exact P.root.edge.symm
    · rw [he]; exact P.root.eh
  intro t ht
  obtain ⟨et,dt⟩ := (mem_lowHits G s t).1 ht
  have htx : t ≠ x := by intro he; rw [he,P.root.dx] at dt; omega
  have hth : t ≠ h := by intro he; rw [he,P.root.dh] at dt; omega
  by_contra hn
  have htR : t ∉ P.core := by
    intro hr
    simp only [core,mem_insert,mem_singleton] at hr
    rcases hr with he | he | he | he | he
    · exact htx he
    · exact hn (by simp [he])
    · exact hth he
    · exact hn (by simp [he])
    · exact hn (by simp [he])
  have hsy : s ≠ y := by intro he; rw [he,P.root.dy] at ds; omega
  have h := P.three_edge_ge_six_all hc htR hsy e es et
  omega

theorem six_neighbour_restriction (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {a s : V} (ha : a = x ∨ a = h) (es : G.Adj a s) :
    s = y ∨ s = x ∨ s = h ∨ G.degree s = 7 := by
  classical
  have e : G.Adj y a := by
    rcases ha with he | he
    · rw [he]; exact P.root.edge.symm
    · rw [he]; exact P.root.eh
  by_cases hs : s ∈ P.core
  · simp only [core,mem_insert,mem_singleton] at hs
    obtain ⟨hz,hu,_⟩ := P.quartic_ends hc
    have da : G.degree a = 6 := by rcases ha with he | he; rw [he,P.root.dx]; rw [he,P.root.dh]
    rcases hs with he | he | he | he | he
    · exact .inr (.inl he)
    · exact .inl he
    · exact .inr (.inr (.inl he))
    · subst s
      have hh := r51c_quartic_all_full G hc hS hz a es.symm
      omega
    · subst s
      have hh := r51c_quartic_all_full G hc hS hu a es.symm
      omega
  · exact .inr (.inr (.inr (P.two_edge_full_all hc hs e es)))

end Main7A2.AuditSpecial.ResidualArms
#print axioms Main7A2.AuditSpecial.ResidualArms.quartic_ends
#print axioms Main7A2.AuditSpecial.ResidualArms.centre_full
#print axioms Main7A2.AuditSpecial.ResidualArms.arms_hits
#print axioms Main7A2.AuditSpecial.ResidualArms.centre_charge
#print axioms Main7A2.AuditSpecial.ResidualArms.six_support_hits
#print axioms Main7A2.AuditSpecial.ResidualArms.six_neighbour_restriction
