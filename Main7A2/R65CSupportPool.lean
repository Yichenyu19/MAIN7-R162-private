import Main7A2.R65CExactOwnerSignatures
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The five-owner equality leaves a four-element pool for the
three isolated owners. Every support in that pool touches
only those owners. -/
theorem r65c_five_owner_support_pool (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hgood : NearGoodFiveFive G)
    (ha : (degreeClass G 5).card = 5) (hd : (PairedFive G).card = 2)
    {x y : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5) :
    let O := degreeClass G 5 \ PairedFive G
    let B := fullNeighbours G y
    let T := degreeClass G 7 \ B
    PairedFive G = {x,y} ∧ fullNeighbours G x = B ∧ B.card = 3 ∧
      O.card = 3 ∧ T.card = 4 ∧
      (∀ v ∈ O, fullNeighbours G v ⊆ T) ∧
      (∀ w ∈ T, lowHits G w ⊆ O) := by
  classical
  dsimp only
  let A := degreeClass G 5
  let D := PairedFive G
  let Q := degreeClass G 7
  let O := A \ D
  let B := fullNeighbours G y
  let T := Q \ B
  have hDA : D ⊆ A := filter_subset _ _
  have hxyD : ({x,y}:Finset V) ⊆ D := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_filter.mpr ⟨(mem_degreeClass G _ 5).2 hx,_,e,hy⟩
    · exact mem_filter.mpr ⟨(mem_degreeClass G _ 5).2 hy,_,e.symm,hx⟩
  have hD : D = {x,y} := (eq_of_subset_of_card_le hxyD (by rw [hd,card_pair e.ne])).symm
  have hO := card_sdiff_add_card_eq_card hDA
  change O.card+D.card=A.card at hO
  change A.card=5 at ha
  change D.card=2 at hd
  have hO3 : O.card=3 := by omega
  obtain ⟨hpair,_⟩ := r65c_five_owner_charge_equalities hc hS hmin hgood ha hd
  have hxD : x ∈ D := hxyD (by simp)
  have hyD : y ∈ D := hxyD (by simp)
  obtain ⟨hBx,hpx⟩ := r65c_half_pair_pure hc hS hmin hgood e.symm hy hx (hpair x hxD)
  obtain ⟨hBy,hpy⟩ := r65c_half_pair_pure hc hS hmin hgood e hx hy (hpair y hyD)
  have hB3 : B.card=3 := hBy
  have hEq : fullNeighbours G x = B := by
    apply eq_of_subset_of_card_le
    · intro w hw
      have hyw : y ∈ lowHits G w := by rw [hpx w hw]; simp
      exact (mem_fullNeighbours G y w).2 ⟨((mem_lowHits G w y).1 hyw).1.symm,((mem_fullNeighbours G x w).1 hw).2⟩
    · rw [hB3,hBx]
  have hBQ : B ⊆ Q := fun w hw => (mem_degreeClass G w 7).2 ((mem_fullNeighbours G y w).1 hw).2
  have hQ := (r51c_min_five_profile G hc hS hmin).1
  have hFive : FiveVertices G = A := by ext v; simp [FiveVertices,A]
  rw [hFive] at hQ
  change Q.card=A.card+2 at hQ
  have hT := card_sdiff_add_card_eq_card hBQ
  change T.card+B.card=Q.card at hT
  have hT4 : T.card=4 := by omega
  have hsub (v : V) (hv : v ∈ O) : fullNeighbours G v ⊆ T := by
    intro w hw
    obtain ⟨ev,hw7⟩ := (mem_fullNeighbours G v w).1 hw
    refine mem_sdiff.mpr ⟨(mem_degreeClass G w 7).2 hw7,?_⟩
    intro hwB
    have hv5 := (mem_degreeClass G v 5).1 (mem_sdiff.mp hv).1
    have h := (mem_lowHits G w v).2 ⟨ev.symm,by omega⟩
    rw [hpy w hwB,← hD] at h
    exact (mem_sdiff.mp hv).2 h
  have hL (w : V) (hw : w ∈ T) : lowHits G w ⊆ O := by
    intro v hv
    obtain ⟨ev,hvle⟩ := (mem_lowHits G w v).1 hv
    have hv5 : G.degree v=5 := by have := hmin v; omega
    refine mem_sdiff.mpr ⟨(mem_degreeClass G v 5).2 hv5,?_⟩
    intro hvD
    rw [hD,mem_insert,mem_singleton] at hvD
    have hw7 := (mem_degreeClass G w 7).1 (mem_sdiff.mp hw).1
    rcases hvD with rfl | rfl
    · have hh := (mem_fullNeighbours G v w).2 ⟨ev.symm,hw7⟩
      rw [hEq] at hh
      exact (mem_sdiff.mp hw).2 hh
    · exact (mem_sdiff.mp hw).2 ((mem_fullNeighbours G v w).2 ⟨ev.symm,hw7⟩)
  exact ⟨hD,hEq,hB3,hO3,hT4,hsub,hL⟩

/-- The isolated owner signatures are actual full-row cardinalities:
a four-row owner has only triple supports; a three-row owner has
two exact double supports and one triple support. -/
theorem r65c_isolated_pool_signature (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hgood : NearGoodFiveFive G)
    (ha : (degreeClass G 5).card = 5) (hd : (PairedFive G).card = 2)
    {v : V} (hv : v ∈ degreeClass G 5 \ PairedFive G) :
    ((fullNeighbours G v).card=4 ∧
      ∀ w ∈ fullNeighbours G v, (lowHits G w).card=3) ∨
    ((fullNeighbours G v).card=3 ∧ (GoodFiveSlots G v).card=2) := by
  classical
  have hv5 := (mem_degreeClass G v 5).1 (mem_sdiff.mp hv).1
  have hn5 (w : V) (e : G.Adj v w) : G.degree w ≠ 5 :=
    fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,w,e,h⟩)
  have hcharge := (r65c_five_owner_charge_equalities hc hS hmin hgood ha hd).2 v hv
  have hs := r65c_third_owner_signature hc hS hmin hv5 hn5
    (fun w hw => r65c_five_owner_no_saturation hc hmin ha hd ((mem_fullNeighbours G v w).1 hw).2) hcharge
  dsimp only at hs
  rcases hs with ⟨hf,hg,hm,hp⟩ | ⟨hf,hg,hm,hp⟩
  · left
    refine ⟨hf,?_⟩
    have hsub : MidFiveSlots G v ⊆ fullNeighbours G v := filter_subset _ _
    have he := eq_of_subset_of_card_le hsub (by rw [hf,hm])
    intro w hw
    have hwM : w ∈ MidFiveSlots G v := he.symm ▸ hw
    exact (mem_filter.mp hwM).2.1
  · exact .inr ⟨hf,hg⟩

end Main7A2
#print axioms Main7A2.r65c_five_owner_support_pool
#print axioms Main7A2.r65c_isolated_pool_signature
