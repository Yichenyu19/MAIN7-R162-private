import Main7A2.CollabSixTwoCubicSaturated
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem two_cubic_missing_clean (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {a : V} (ha : G.degree a=3) :
    ∃ b r s c d : V,
      G.degree b=5 ∧ G.Adj a b ∧ degreeClass G 5={b} ∧
      r≠s ∧ activeSix G={r,s} ∧
      c∈CleanSix G ∧ d∈CleanSix G ∧ c≠d ∧
      (CleanSix G).filter (fun v => ¬G.Adj r v)={c} ∧
      (CleanSix G).filter (fun v => ¬G.Adj s v)={d} ∧
      (CleanSix G).filter (G.Adj b)={c,d} ∧
      (∀ q∈activeSix G,G.Adj q b) ∧
      (∀ q∈CleanSix G, neighboursIn G (activeSix G) q+
        neighboursIn G ({b}:Finset V) q=2) := by
  classical
  obtain ⟨b,hb,eb,hWs,hbc,hrows,hcrows⟩ := two_cubic_saturated hc h2 hQ ha
  obtain ⟨_,hC,hR⟩ := two_cubic_population hc h2 hQ ha
  obtain ⟨r,s,hrs,hRs⟩ := card_eq_two.mp hR
  have hr : r∈activeSix G := by rw [hRs]; simp
  have hs : s∈activeSix G := by rw [hRs]; simp
  have hr3 := (hrows r hr).2
  have hs3 := (hrows s hs).2
  rw [r35c_neighboursIn_card] at hr3 hs3
  have hr1 : ((CleanSix G).filter (fun v => ¬G.Adj r v)).card=1 := by
    have h := card_filter_add_card_filter_not (s:=CleanSix G) (G.Adj r)
    omega
  have hs1 : ((CleanSix G).filter (fun v => ¬G.Adj s v)).card=1 := by
    have h := card_filter_add_card_filter_not (s:=CleanSix G) (G.Adj s)
    omega
  obtain ⟨c,hrc⟩ := card_eq_one.mp hr1
  obtain ⟨d,hsd⟩ := card_eq_one.mp hs1
  have hrcm : c∈(CleanSix G).filter (fun v => ¬G.Adj r v) := by rw [hrc]; simp
  have hsdm : d∈(CleanSix G).filter (fun v => ¬G.Adj s v) := by rw [hsd]; simp
  obtain ⟨hcC,hnrc⟩ := mem_filter.mp hrcm
  obtain ⟨hdC,hnsd⟩ := mem_filter.mp hsdm
  have hcd : c≠d := by
    intro he
    subst d
    have h := hcrows c hcC
    rw [hRs,r35c_neighboursIn_card,r35c_neighboursIn_card] at h
    have hncr : ¬G.Adj c r := fun e => hnrc e.symm
    have hncs : ¬G.Adj c s := fun e => hnsd e.symm
    have hz : ({r,s}:Finset V).filter (G.Adj c)=∅ := by simp [hncr,hncs]
    rw [hz,card_empty] at h
    have hle := card_filter_le ({b}:Finset V) (G.Adj c)
    rw [card_singleton] at hle
    omega
  have hcb : G.Adj b c := by
    by_contra hn
    have h := hcrows c hcC
    rw [hRs,r35c_neighboursIn_card,r35c_neighboursIn_card] at h
    have hncr : ¬G.Adj c r := fun e => hnrc e.symm
    have hncb : ¬G.Adj c b := fun e => hn e.symm
    have hz : ({b}:Finset V).filter (G.Adj c)=∅ := by rw [filter_singleton,if_neg hncb]
    rw [hz,card_empty] at h
    have hsub : ({r,s}:Finset V).filter (G.Adj c) ⊆ {s} := by
      intro v hv
      rcases mem_insert.mp (mem_filter.mp hv).1 with he|he
      · subst v
        exact (hncr (mem_filter.mp hv).2).elim
      · exact he
    have hh := card_le_card hsub
    rw [card_singleton] at hh
    omega
  have hdb : G.Adj b d := by
    by_contra hn
    have h := hcrows d hdC
    rw [hRs,r35c_neighboursIn_card,r35c_neighboursIn_card] at h
    have hnds : ¬G.Adj d s := fun e => hnsd e.symm
    have hndb : ¬G.Adj d b := fun e => hn e.symm
    have hz : ({b}:Finset V).filter (G.Adj d)=∅ := by rw [filter_singleton,if_neg hndb]
    rw [hz,card_empty] at h
    have hsub : ({r,s}:Finset V).filter (G.Adj d) ⊆ {r} := by
      intro v hv
      rcases mem_insert.mp (mem_filter.mp hv).1 with he|he
      · exact mem_singleton.mpr he
      · rw [mem_singleton] at he
        subst v
        exact (hnds (mem_filter.mp hv).2).elim
    have hh := card_le_card hsub
    rw [card_singleton] at hh
    omega
  have hbcd : (CleanSix G).filter (G.Adj b)={c,d} := by
    symm
    apply eq_of_subset_of_card_le
    · intro v hv
      rcases mem_insert.mp hv with he|he
      · subst v
        exact mem_filter.mpr ⟨hcC,hcb⟩
      · rw [mem_singleton] at he
        subst v
        exact mem_filter.mpr ⟨hdC,hdb⟩
    · rw [r35c_neighboursIn_card] at hbc
      rw [card_insert_of_notMem (by simpa using hcd),card_singleton]
      omega
  exact ⟨b,r,s,c,d,hb,eb,hWs,hrs,hRs,hcC,hdC,hcd,hrc,hsd,hbcd,
    fun q hq => (hrows q hq).1,hcrows⟩

end Main7A2.Collab
#print axioms Main7A2.Collab.two_cubic_missing_clean
