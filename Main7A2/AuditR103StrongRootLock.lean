import Main7A2.AuditR103StrongPartition
import Main7A2.AuditR103WeakPaletteBoundary
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ResidualArms
open LockedBoundary PaletteBoundary
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y h q w v z u : V} (P : ResidualArms G x y h q w v z u)
include P

def core (_P : ResidualArms G x y h q w v z u) : Finset V := {x,y,h,z,u}

theorem outside_roots {s : V} (hs : s ∉ P.core) : s ≠ x ∧ s ≠ y := by
  constructor <;> intro he <;> exact hs (by simp [core,he])

/-- Every cross-palette component from the five root reaches a
physical second endpoint in the fixed five-point set. This is
strictly weaker than an elementary cover of the whole palette. -/
theorem root_endpoint (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {m c : Fin 7} (hm : φ.Missing y m) (hcy : ¬ φ.Missing y c) :
    ∃ r ∈ P.core, r ≠ y ∧ (φ.twoColour c m).Reachable y r ∧
      (∃! s, (φ.twoColour c m).Adj r s) := by
  classical
  by_cases hcx : φ.Missing x c
  · have hmx : ¬ φ.Missing x m := fun hh => hc.no_seven_colour ⟨φ.restoreEdge m hh hm⟩
    have hl := φ.reachable_missing_of_uncolourable hc.no_seven_colour c m hcx hm
    exact ⟨x,by simp [core],P.root.edge.ne,hl.symm,
      NearOrbit.endpoint_of_missing_present φ hcx hmx⟩
  have hcR : c ∈ commonPresent φ := mem_filter.mpr ⟨mem_univ _,hcx,hcy⟩
  obtain ⟨hf,d,hdR,hhd,hdt,_,_⟩ := P.root.fan_form_unconditional hc φ P.f P.l
  have hpair : commonPresent φ = {d,φ.colour P.f} := by
    have hcard := commonPresent_card hc P.root.edge φ
    rw [P.root.dx,P.root.dy] at hcard
    symm
    apply eq_of_subset_of_card_le
    · intro e he
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl | rfl
      · exact hdR
      · exact hf
    · rw [card_pair hdt]
      omega
  have hcomm : φ.twoColour m c = φ.twoColour c m := by
    ext a b
    constructor <;> rintro ⟨e,he⟩ <;> exact ⟨e,he.symm⟩
  rw [hpair,mem_insert,mem_singleton] at hcR
  rcases hcR with hd | ht
  · have hhc : φ.Missing h c := hd.symm ▸ hhd
    have hhm : ¬ φ.Missing h m := by
      intro hh
      obtain ⟨a,ha⟩ := six_missing_singleton P.root.edge P.root.dh P.root.hx P.root.eh.ne.symm φ
      have h1 : c ∈ φ.retainedMissing univ h := mem_filter.mpr ⟨mem_univ _,hhc⟩
      have h2 : m ∈ φ.retainedMissing univ h := mem_filter.mpr ⟨mem_univ _,hh⟩
      rw [ha,mem_singleton] at h1 h2
      exact hcy (h1.trans h2.symm ▸ hm)
    have hl := P.root.six_lock hc φ P.f hf (hd.symm ▸ hdR) hhc hm
    rw [hcomm] at hl
    exact ⟨h,by simp [core],P.root.eh.ne.symm,hl.symm,
      NearOrbit.endpoint_of_missing_present φ hhc hhm⟩
  · obtain ⟨_,_,_,hU⟩ := P.partition hc φ
    have hmU : m ∈ φ.retainedMissing univ z ∪ φ.retainedMissing univ u := by
      rw [hU]
      exact mem_erase.mpr ⟨fun he => (mem_filter.mp hf).2.2 (he ▸ hm),mem_univ _⟩
    obtain ⟨hg,hk⟩ := P.arms_same hc φ
    rcases mem_union.mp hmU with hz | hu
    · have hl := P.root.arm_lock hc φ P.f hf P.ew P.hwx P.hwh P.hwq P.hzx P.hzy P.dz P.g hm
      rw [hg,← ht,hcomm] at hl
      exact ⟨z,by simp [core],P.hzy,hl.symm,
        NearOrbit.endpoint_of_present_missing φ
          (fun hh => hh P.g.symm ((φ.symmetric P.g.symm).trans (hg.trans ht.symm)))
          (mem_filter.mp hz).2⟩
    · have hl := P.root.arm_lock hc φ P.f hf P.ev P.hvx P.hvh P.hvq P.hux P.huy P.du P.k hm
      rw [hk,← ht,hcomm] at hl
      exact ⟨u,by simp [core],P.huy,hl.symm,
        NearOrbit.endpoint_of_present_missing φ
          (fun hh => hh P.k.symm ((φ.symmetric P.k.symm).trans (hk.trans ht.symm)))
          (mem_filter.mp hu).2⟩

theorem root_separation (hc : SevenCritical G) : RootSeparation (FanRoot G x y) P.core y := by
  intro φ s hs c m hcY hmY hsM hreach
  obtain ⟨r,hr,hrY,hrL,hrE⟩ := P.root_endpoint hc φ hmY hcY
  have hsr : r ≠ s := fun he => hs (he ▸ hr)
  have hsy : y ≠ s := fun he => hs (by simp [core,← he])
  have hsE : ∃! a, (φ.twoColour c m).Adj s a := by
    rcases hsM with hh | hh
    · exact NearOrbit.endpoint_of_missing_present φ hh.1 hh.2
    · exact NearOrbit.endpoint_of_present_missing φ hh.1 hh.2
  exact φ.three_kempe_ends_separate hrY.symm hsy hsr
    (NearOrbit.endpoint_of_present_missing φ hcY hmY) hrE hsE hrL hreach.symm

theorem outside_degree (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {s : V} (hs : s ∉ P.core)
    (hn : ∀ c, ¬ φ.Missing s c) : G.degree s = 7 := by
  classical
  have hroot := P.outside_roots hs
  have h := remote_missing_card P.root.edge hroot.1 hroot.2 φ
  have he : φ.retainedMissing univ s = ∅ := by
    ext c
    simp only [notMem_empty,iff_false]
    intro hm
    exact hn c (mem_filter.mp hm).2
  rw [he,card_empty] at h
  have hmax := hc.max_degree_le s
  omega

theorem one_edge_full (hc : SevenCritical G)
    {s : V} (hs : s ∉ P.core) (e : G.Adj y s) : G.degree s = 7 := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour P.root.edge
  let A := (univ : Finset (Fin 7)) \ φ.retainedMissing univ y
  let T : BoundaryTable (FanRoot G x y) P.core y A :=
    ⟨φ,by intro c; simp [A,retainedMissing]⟩
  have hroot := P.outside_roots hs
  have l : (FanRoot G x y).Adj y s := (fanRoot_adj_of_ne e.symm hroot.1 hroot.2).symm
  have hcnt := φ.degree_add_fanMissing P.root.edge y
  simp only [P.root.dy,or_true,ite_true] at hcnt
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  exact P.outside_degree hc φ hs (locked_adjacent_no_missing T (P.root_separation hc)
    (by simp [core]) hs l b (by simp [A,hb]))

theorem two_edge_full (hc : SevenCritical G)
    {s t : V} (hs : s ∉ P.core) (ht : t ∉ P.core)
    (e : G.Adj y s) (f : G.Adj s t) : G.degree t = 7 := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour P.root.edge
  let A := (univ : Finset (Fin 7)) \ φ.retainedMissing univ y
  let T : BoundaryTable (FanRoot G x y) P.core y A :=
    ⟨φ,by intro c; simp [A,retainedMissing]⟩
  have hroot := P.outside_roots hs
  have l : (FanRoot G x y).Adj y s := (fanRoot_adj_of_ne e.symm hroot.1 hroot.2).symm
  have j : (FanRoot G x y).Adj t s := (fanRoot_adj_of_ne f hroot.1 hroot.2).symm
  have hcnt := φ.degree_add_fanMissing P.root.edge y
  simp only [P.root.dy,or_true,ite_true] at hcnt
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  obtain ⟨c,hc',hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b}:Finset (Fin 7)).card < (φ.retainedMissing univ y).card by simp; omega)
  exact P.outside_degree hc φ ht (locked_tight_path_no_missing T (P.root_separation hc)
    (by simp [core]) ht l j (b₁ := b) (b₂ := c) (by simp [A,hb]) (by simp [A,hc'])
    (fun he => hn (by simp [he])))

theorem three_edge_ge_six (hc : SevenCritical G)
    {s t r : V} (hs : s ∉ P.core) (ht : t ∉ P.core) (hr : r ∉ P.core)
    (e : G.Adj y s) (f : G.Adj s t) (g : G.Adj t r) : 6 ≤ G.degree r := by
  classical
  by_contra hn
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour P.root.edge
  let A := (univ : Finset (Fin 7)) \ φ.retainedMissing univ y
  let T : BoundaryTable (FanRoot G x y) P.core y A :=
    ⟨φ,by intro c; simp [A,retainedMissing]⟩
  have hcnt := φ.degree_add_fanMissing P.root.edge y
  simp only [P.root.dy,or_true,ite_true] at hcnt
  have hA : A.card = 4 := by
    dsimp [A]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have hsR := P.outside_roots hs
  have htR := P.outside_roots ht
  have hrR := P.outside_roots hr
  have l₁ : (FanRoot G x y).Adj y s := (fanRoot_adj_of_ne e.symm hsR.1 hsR.2).symm
  have l₂ : (FanRoot G x y).Adj s t := fanRoot_adj_of_ne f hsR.1 hsR.2
  have l₃ : (FanRoot G x y).Adj r t := (fanRoot_adj_of_ne g htR.1 htR.2).symm
  have hVac := remote_missing_card P.root.edge hrR.1 hrR.2 φ
  exact locked_three_edge_no_two_missing T (P.root_separation hc) (by simp [core]) hr hA l₁ l₂ l₃
    (by change 2 ≤ (φ.retainedMissing univ r).card; omega)

end Main7A2.AuditSpecial.ResidualArms
#print axioms Main7A2.AuditSpecial.ResidualArms.root_endpoint
#print axioms Main7A2.AuditSpecial.ResidualArms.root_separation
#print axioms Main7A2.AuditSpecial.ResidualArms.one_edge_full
#print axioms Main7A2.AuditSpecial.ResidualArms.two_edge_full
#print axioms Main7A2.AuditSpecial.ResidualArms.three_edge_ge_six
