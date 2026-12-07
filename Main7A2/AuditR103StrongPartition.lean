import Main7A2.AuditR102TwoStrongUnconditional
import Main7A2.AuditR84R66SharedSixGeometry
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ResidualArms
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y h q w v z u : V} (P : ResidualArms G x y h q w v z u)
include P

theorem arms_same (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7) :
    φ.colour P.g = φ.colour P.f ∧ φ.colour P.k = φ.colour P.f := by
  obtain ⟨_,c,_,_,_,_,ha⟩ := P.root.fan_form_unconditional hc φ P.f P.l
  exact ⟨ha w P.ew P.hwx P.hwh P.hwq z P.hzx P.hzy P.dz P.g,
    ha v P.ev P.hvx P.hvh P.hvq u P.hux P.huy P.du P.k⟩

theorem ends_ne (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7) :
    z ≠ u := by
  intro he
  subst u
  obtain ⟨hg,hk⟩ := P.arms_same hc φ
  exact φ.proper P.g.symm P.k.symm P.hwv
    ((φ.symmetric P.g.symm).trans (hg.trans (hk.symm.trans (φ.symmetric P.k.symm).symm)))

theorem no_shared_y (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {m : Fin 7} (hm : φ.Missing y m) (hz : φ.Missing z m) (hu : φ.Missing u m) : False := by
  have hf := P.root.third_common hc φ P.f P.l
  obtain ⟨hg,hk⟩ := P.arms_same hc φ
  have h1 := P.root.arm_lock hc φ P.f hf P.ew P.hwx P.hwh P.hwq P.hzx P.hzy P.dz P.g hm
  have h2 := P.root.arm_lock hc φ P.f hf P.ev P.hvx P.hvh P.hvq P.hux P.huy P.du P.k hm
  rw [hg] at h1
  rw [hk] at h2
  exact φ.three_kempe_ends_separate P.hzy.symm P.huy.symm (P.ends_ne hc φ)
    (NearOrbit.endpoint_of_missing_present φ hm (mem_filter.mp hf).2.2)
    (NearOrbit.endpoint_of_missing_present φ hz (fun hh => hh P.g.symm ((φ.symmetric P.g.symm).trans hg)))
    (NearOrbit.endpoint_of_missing_present φ hu (fun hh => hh P.k.symm ((φ.symmetric P.k.symm).trans hk)))
    h1.symm h2.symm

omit P in
/-- A cross-palette root path ending at a specified internal vertex
cannot contain a different vertex missing its present colour. -/
theorem missing_endpoint_away (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {r s : V} {m c : Fin 7} (hmy : φ.Missing y m) (hyc : ¬ φ.Missing y c)
    (hrc : φ.Missing r c) (hrm : ¬ φ.Missing r m)
    (hyr : y ≠ r) (hys : y ≠ s) (hrs : r ≠ s)
    (hl : (φ.twoColour m c).Reachable y r) (hsc : φ.Missing s c) :
    ¬ (φ.twoColour m c).Reachable y s := by
  intro hs
  by_cases hsm : φ.Missing s m
  · exact hys (NearOrbit.isolated_of_two_missing φ hsm hsc hs.symm)
  · exact φ.three_kempe_ends_separate hyr hys hrs
      (NearOrbit.endpoint_of_missing_present φ hmy hyc)
      (NearOrbit.endpoint_of_present_missing φ hrm hrc)
      (NearOrbit.endpoint_of_present_missing φ hsm hsc) hl hs

theorem no_shared (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {c : Fin 7} (hz : φ.Missing z c) (hu : φ.Missing u c) : False := by
  classical
  by_cases hy : φ.Missing y c
  · exact P.no_shared_y hc φ hy hz hu
  have hcnt := φ.degree_add_fanMissing P.root.edge y
  simp only [P.root.dy,or_true,ite_true] at hcnt
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  have hmy := (mem_filter.mp hm).2
  have hmc : m ≠ c := fun he => hy (he ▸ hmy)
  have hsep : ¬ (φ.twoColour m c).Reachable y z ∧ ¬ (φ.twoColour m c).Reachable y u := by
    by_cases hx : φ.Missing x c
    · have h1 := five_six_exterior_outside_swap hc P.root.edge φ P.hzx P.hzy hx hmy (.inl hz)
      have h2 := five_six_exterior_outside_swap hc P.root.edge φ P.hux P.huy hx hmy (.inl hu)
      exact ⟨fun hh => h1.2 (by
        have he : φ.twoColour m c = φ.twoColour c m := by
          ext a b
          constructor <;> rintro ⟨e,he⟩ <;> exact ⟨e,he.symm⟩
        rw [← he]; exact hh.symm),
        fun hh => h2.2 (by
          have he : φ.twoColour m c = φ.twoColour c m := by
            ext a b
            constructor <;> rintro ⟨e,he⟩ <;> exact ⟨e,he.symm⟩
          rw [← he]; exact hh.symm)⟩
    · have hcR : c ∈ commonPresent φ := mem_filter.mpr ⟨mem_univ _,hx,hy⟩
      obtain ⟨hf,d,hdR,hhd,hdt,_,_⟩ := P.root.fan_form_unconditional hc φ P.f P.l
      have hpair : commonPresent φ = {d,φ.colour P.f} := by
        have hcard := commonPresent_card hc P.root.edge φ
        rw [P.root.dx,P.root.dy] at hcard
        symm
        apply eq_of_subset_of_card_le
        · intro r hr
          simp only [mem_insert,mem_singleton] at hr
          rcases hr with rfl | rfl
          · exact hdR
          · exact hf
        · rw [card_pair hdt]
          omega
      have hct : c ≠ φ.colour P.f := by
        intro he
        exact hz P.g.symm ((φ.symmetric P.g.symm).trans ((P.arms_same hc φ).1.trans he.symm))
      have he : c = d := by
        rw [hpair,mem_insert,mem_singleton] at hcR
        exact hcR.resolve_right hct
      have hhc : φ.Missing h c := he.symm ▸ hhd
      have hhm : ¬ φ.Missing h m := by
        intro hh
        obtain ⟨a,ha⟩ := six_missing_singleton P.root.edge P.root.dh P.root.hx P.root.eh.ne.symm φ
        have h1 : m ∈ φ.retainedMissing univ h := mem_filter.mpr ⟨mem_univ _,hh⟩
        have h2 : c ∈ φ.retainedMissing univ h := mem_filter.mpr ⟨mem_univ _,hhc⟩
        rw [ha,mem_singleton] at h1 h2
        exact hmc (h1.trans h2.symm)
      have hhz : h ≠ z := by
        intro e
        have hh := P.root.dh
        rw [e] at hh
        have := P.dz
        omega
      have hhu : h ≠ u := by
        intro e
        have hh := P.root.dh
        rw [e] at hh
        have := P.du
        omega
      have hl := P.root.six_lock hc φ P.f hf hcR hhc hmy
      exact ⟨missing_endpoint_away φ hmy hy hhc hhm P.root.eh.ne P.hzy.symm hhz hl.symm hz,
        missing_endpoint_away φ hmy hy hhc hhm P.root.eh.ne P.huy.symm hhu hl.symm hu⟩
  let ψ := φ.kempeSwap m c y
  have hcy : ψ.Missing y c :=
    (φ.missing_kempeSwap m c c y y SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hmy)
  exact P.no_shared_y hc ψ hcy
    ((φ.missing_kempeSwap_of_not_reachable m c c y z hsep.1).2 hz)
    ((φ.missing_kempeSwap_of_not_reachable m c c y u hsep.2).2 hu)

theorem partition (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7) :
    G.degree z = 4 ∧ G.degree u = 4 ∧
      Disjoint (φ.retainedMissing univ z) (φ.retainedMissing univ u) ∧
      φ.retainedMissing univ z ∪ φ.retainedMissing univ u = univ.erase (φ.colour P.f) := by
  classical
  let A := φ.retainedMissing univ z
  let B := φ.retainedMissing univ u
  have hd : Disjoint A B := disjoint_left.mpr (fun _ ha hb =>
    P.no_shared hc φ (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  obtain ⟨hg,hk⟩ := P.arms_same hc φ
  have hsub : A ∪ B ⊆ (univ : Finset (Fin 7)).erase (φ.colour P.f) := by
    intro r hr
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro he
    subst r
    rcases mem_union.mp hr with h | h
    · exact (mem_filter.mp h).2 P.g.symm ((φ.symmetric P.g.symm).trans hg)
    · exact (mem_filter.mp h).2 P.k.symm ((φ.symmetric P.k.symm).trans hk)
  have h1 := φ.degree_add_fanMissing P.root.edge z
  have h2 := φ.degree_add_fanMissing P.root.edge u
  simp only [P.hzx,P.hzy,or_self,ite_false,Nat.add_zero] at h1
  simp only [P.hux,P.huy,or_self,ite_false,Nat.add_zero] at h2
  change G.degree z + A.card = 7 at h1
  change G.degree u + B.card = 7 at h2
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hd] at hle
  have h6 : ((univ : Finset (Fin 7)).erase (φ.colour P.f)).card = 6 := by simp
  change A.card + B.card ≤ _ at hle
  have hz := P.dz
  have hu := P.du
  refine ⟨by omega,by omega,hd,?_⟩
  apply eq_of_subset_of_card_le hsub
  rw [card_union_of_disjoint hd,h6]
  change 6 ≤ A.card + B.card
  omega

end Main7A2.AuditSpecial.ResidualArms
#print axioms Main7A2.AuditSpecial.ResidualArms.arms_same
#print axioms Main7A2.AuditSpecial.ResidualArms.ends_ne
#print axioms Main7A2.AuditSpecial.ResidualArms.no_shared_y
#print axioms Main7A2.AuditSpecial.ResidualArms.missing_endpoint_away
#print axioms Main7A2.AuditSpecial.ResidualArms.no_shared
#print axioms Main7A2.AuditSpecial.ResidualArms.partition
