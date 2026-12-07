import Main7A2.R76CReserveProject
import Main7A2.CollabAugmentParity
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The reserve augmentation has an actual perfect matching.
The proof projects actual odd components directly, with no
external density premise and no hypothetical colour table. -/
theorem r76c_reserve_augment_exists (hc : SevenCritical G)
    (hS : defectSum G≤2) (hmin : ∀ v, 5≤G.degree v)
    (hodd : Odd (Fintype.card V)) {q q' : V}
    (e : G.Adj q q') (hq : HighFiveContact G q) (hq' : G.degree q'=7)
    (hchoose : Fintype.card V=13 → ∀ B, ReserveSixSet G q B → q'∈B) :
    ∃ N : (Collab.reserveAugment (G.induce {v : V | v≠q ∧ v≠q'})
      {v | (v : V) ∈ ReserveFive G q}).Subgraph, N.IsPerfectMatching := by
  classical
  let W : Set V := {v | v≠q ∧ v≠q'}
  let J := G.induce W
  let A : Set W := {v | (v : V) ∈ ReserveFive G q}
  let H := Collab.reserveAugment J A
  change ∃ N : H.Subgraph, N.IsPerfectMatching
  by_contra hn
  obtain ⟨a,M,hm,hverts⟩ := Collab.odd_double_delete_near hc hS hmin hodd e.ne.symm
  obtain ⟨U,hu⟩ : ∃ U : Set (Option W), H.IsTutteViolator U := by
    simpa only [SimpleGraph.tutte,not_forall,not_not] using hn
  have hu' : (Collab.reserveAugment (G.induce {v : V | v≠q ∧ v≠q'})
      {v | (v : V) ∈ ReserveFive G q}).IsTutteViolator U := hu
  obtain ⟨hnone,_,hcount⟩ := Collab.augment_violator_saturated hm hverts U hu'
  letI : DecidableEq (Option W) := Classical.decEq _
  let Z := U.toFinset
  have hZU : (↑Z : Set (Option W))=U := Set.coe_toFinset _
  have hz : none ∉ Z := by simpa [Z] using hnone
  let D := (⊤ : H.Subgraph).deleteVerts (↑Z : Set (Option W))
  let P := TuttePartition.ofComponents H Z
  let T := (univ : Finset D.coe.ConnectedComponent).filter (fun i => Odd (P.blocks i).card)
  have hT : T.card=D.coe.oddComponents.ncard := by
    have he : (↑T : Set D.coe.ConnectedComponent)=D.coe.oddComponents := by
      ext i
      simp [T,P,TuttePartition.card_ofComponents_block]
    rw [← he,Set.ncard_coe_finset]
  have hZ : Z.card=U.ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hgap : Z.card+2≤T.card := by
    rw [hT,hZ]
    unfold D
    rw [hZU]
    exact le_of_eq hcount.symm
  obtain ⟨I,⟨R⟩⟩ := r76c_physical_from_augmented (G := G) e.ne Z hz P hgap
  exact r75c_reserve_obstruction_impossible hc hS hmin hodd hq.1 hq' e hq.2.1 hq.2.2 hchoose R

theorem r76c_min_five_odd_impossible (hc : SevenCritical G)
    (hS : defectSum G≤2) (hmin : ∀ v, 5≤G.degree v)
    (hodd : Odd (Fintype.card V)) (density : SixSupport.KernelDensity V) : False := by
  obtain ⟨q,q',e,hq,hq',hchoose⟩ := r75c_choose_high_edge hc hS hmin hodd
  obtain ⟨N,hN⟩ := r76c_reserve_augment_exists hc hS hmin hodd e hq hq' hchoose
  exact r71c_reserve_augment_impossible hc hS hmin hodd density e hq.1 hq' hq.2.1 N hN

/-- The full minimum-five branch, even and odd, conditional only on
the two explicit density interfaces used in the fixed A2 proof. -/
theorem r76c_min_five_impossible (hc : SevenCritical G)
    (hS : defectSum G≤2) (hmin : ∀ v, 5≤G.degree v)
    (density : ∀ (F : SimpleGraph V), ∀ [Fintype F.support],
      SmallSixCriticalDensity F.support 10) (allDensity : SixSupport.KernelDensity V) : False := by
  by_cases h : Even (Fintype.card V)
  · exact r70c_min_five_even_impossible hc hS hmin h density allDensity
  · exact r76c_min_five_odd_impossible hc hS hmin (Nat.not_even_iff_odd.mp h) allDensity

end Main7A2
#print axioms Main7A2.r76c_reserve_augment_exists
#print axioms Main7A2.r76c_min_five_odd_impossible
#print axioms Main7A2.r76c_min_five_impossible
