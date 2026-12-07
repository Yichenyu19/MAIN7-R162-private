import Main7A2.AuditR102ResidualSecondLock
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ResidualArms
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y h q w v z u : V} (P : ResidualArms G x y h q w v z u)
include P

/-- The final pivot uses only the retained strong arm's colour
and the forced vacancy at h, not the second arm's colour. -/
theorem pivot_ready (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hj : φ.colour P.j ∈ commonPresent φ)
    (hg : φ.colour P.g = φ.colour P.l)
    (ha : φ.Missing x (φ.colour P.a))
    (hz : φ.Missing z (φ.colour P.a)) : False := by
  classical
  let a := φ.colour P.a
  let r := φ.colour P.l
  let t := φ.colour P.j
  let b := φ.colour P.f
  have hht : φ.Missing h t := P.second_case_missing hc φ hj hg
  have har : a ≠ r := φ.proper P.a P.l P.hwh
  have hat : a ≠ t := φ.proper P.a P.j P.hwv
  have hrt : r ≠ t := φ.proper P.l P.j P.hvh.symm
  have hbr : b ≠ r := φ.proper P.f P.l P.hq_ne.symm
  have hbt : b ≠ t := φ.proper P.f P.j P.hvq.symm
  have hw7 := (P.root.arms w P.ew P.hwx P.hwh P.hwq).1
  have hzh : z ≠ h := by
    intro he
    have hd := P.dz
    rw [he,P.root.dh] at hd
    omega
  have hwz : w ≠ z := P.ez.ne
  obtain ⟨ρ,hkeep,hY,haway,_,hfill,haW⟩ := quartic_move_root φ P.root.edge P.a ha
  let g₁ : (FanRoot G w y).Adj w z :=
    (fanRoot_spoke_iff.mpr ⟨P.ez,P.hzy⟩)
  let l₁ : (FanRoot G w y).Adj y h :=
    (fanRoot_adj_of_ne P.root.eh.symm P.hwh.symm P.root.eh.ne.symm).symm
  let f₁ : (FanRoot G w y).Adj y q :=
    (fanRoot_adj_of_ne P.root.eq.symm P.hwq.symm P.root.eq.ne.symm).symm
  let e₁ : (FanRoot G w y).Adj y x :=
    (fanRoot_adj_of_ne P.root.edge P.hwx.symm P.root.edge.ne).symm
  have hg₁ : ρ.colour g₁ = r := (hkeep P.g g₁).trans hg
  have hl₁ : ρ.colour l₁ = r := hkeep P.l l₁
  have hf₁ : ρ.colour f₁ = b := hkeep P.f f₁
  have he₁ : ρ.colour e₁ = a := hfill e₁
  have hza : ρ.Missing z a := haway P.hzy P.hzx hz
  have hht₁ : ρ.Missing h t := haway P.root.eh.ne.symm P.root.hx hht
  obtain ⟨σ,_,hkeep₂,hmiss₂,hrW,_⟩ := recolour_edge_exact ρ g₁ haW hza
  have hl₂ : σ.colour l₁ = r := (hkeep₂ l₁ (quartic_pair_ne P.ew.ne P.hzy.symm)).trans hl₁
  have hf₂ : σ.colour f₁ = b := (hkeep₂ f₁ (quartic_pair_ne P.ew.ne P.hzy.symm)).trans hf₁
  have he₂ : σ.colour e₁ = a := (hkeep₂ e₁ (quartic_pair_ne P.ew.ne P.hzy.symm)).trans he₁
  have hrW' : σ.Missing w (σ.colour l₁) := (hg₁.trans hl₂.symm) ▸ hrW
  have hht₂ : σ.Missing h t := hmiss₂ (.inl hat.symm) hht₁
  obtain ⟨χ,hkeep₃,_,haway₃,_,_,hhr⟩ := quartic_move_root σ P.ew.symm l₁ hrW'
  have hhq := P.hq_ne
  let R' : TwoStrongCommonRoot G h y x q :=
    { edge := P.root.eh.symm
      dx := P.root.dh
      dy := P.root.dy
      dh := P.root.dx
      eh := P.root.edge.symm
      hx := P.root.hx.symm
      dq := P.root.dq
      eq := P.root.eq
      qx := hhq.symm
      arms := fun w' ew' hwh hwx hwq => by
        obtain ⟨hw7',z',hzx',hzy',ez',hz'⟩ := P.root.arms w' ew' hwx hwh hwq
        have hzh' : z' ≠ h := by
          intro he
          rw [he,P.root.dh] at hz'
          omega
        exact ⟨hw7',z',hzh',hzy',ez',hz'⟩ }
  let f₃ : (FanRoot G h y).Adj y q :=
    (fanRoot_adj_of_ne P.root.eq.symm hhq.symm P.root.eq.ne.symm).symm
  let e₃ : (FanRoot G h y).Adj y x :=
    (fanRoot_adj_of_ne P.root.edge P.root.hx.symm P.root.edge.ne).symm
  have hf₃ : χ.colour f₃ = b := (hkeep₃ f₁ f₃).trans hf₂
  have he₃ : χ.colour e₃ = a := (hkeep₃ e₁ e₃).trans he₂
  have hht₃ : χ.Missing h t := haway₃ P.root.eh.ne.symm P.hwh.symm hht₂
  have hhr₃ : χ.Missing h r := hl₂ ▸ hhr
  have hcnt := χ.degree_add_fanMissing P.root.eh.symm h
  simp only [P.root.dh,true_or,ite_true] at hcnt
  have hset : χ.retainedMissing univ h = {r,t} := by
    symm
    apply eq_of_subset_of_card_le
    · intro c hc'
      simp only [mem_insert,mem_singleton] at hc'
      rcases hc' with hc' | hc'
      · exact mem_filter.mpr ⟨mem_univ _,hc'.symm ▸ hhr₃⟩
      · exact mem_filter.mpr ⟨mem_univ _,hc'.symm ▸ hht₃⟩
    · rw [card_pair hrt]
      omega
  have hpres {c : Fin 7} (hcr : c ≠ r) (hct : c ≠ t) : ¬ χ.Missing h c := by
    intro hm
    have hc' : c ∈ χ.retainedMissing univ h := mem_filter.mpr ⟨mem_univ _,hm⟩
    rw [hset,mem_insert,mem_singleton] at hc'
    exact hc'.elim hcr hct
  have hfR : χ.colour f₃ ∈ commonPresent χ :=
    mem_filter.mpr ⟨mem_univ _,by rw [hf₃]; exact hpres hbr hbt,fun hm => hm f₃ rfl⟩
  obtain ⟨_,_,_,_,ha',_⟩ := R'.fan_form hc χ f₃ e₃ hfR
  rw [he₃] at ha'
  exact hpres har hat ha'

/-- Prepare the vacancy needed for the pivot by one protected
outside exchange; if it is absent at the low end, counting forces
a vacancy of the five root there. -/
theorem second_case_impossible (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hj : φ.colour P.j ∈ commonPresent φ)
    (hl : φ.colour P.l ∈ commonPresent φ)
    (hg : φ.colour P.g = φ.colour P.l)
    (ha : φ.colour P.a ∉ commonPresent φ) : False := by
  classical
  have hax : φ.Missing x (φ.colour P.a) := by
    by_contra hn
    exact ha (mem_filter.mpr ⟨mem_univ _,hn,fun hm => hm P.a rfl⟩)
  by_cases hza : φ.Missing z (φ.colour P.a)
  · exact P.pivot_ready hc φ hj hg hax hza
  have hex : ∃ m, φ.Missing y m ∧ φ.Missing z m := by
    by_contra hnone
    have hsub : φ.retainedMissing univ z ⊆ (φ.retainedMissing univ x).erase (φ.colour P.a) ∪
        (commonPresent φ).erase (φ.colour P.l) := by
      intro d hd
      have hm := (mem_filter.mp hd).2
      by_cases hdx : φ.Missing x d
      · exact mem_union_left _ (mem_erase.mpr ⟨fun he => hza (he ▸ hm),
          mem_filter.mpr ⟨mem_univ _,hdx⟩⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨fun he =>
          hm P.g.symm ((φ.symmetric P.g.symm).trans (hg.trans he.symm)),
          mem_filter.mpr ⟨mem_univ _,hdx,fun hy => hnone ⟨d,hy,hm⟩⟩⟩)
    have hc' := commonPresent_card hc P.root.edge φ
    rw [P.root.dx,P.root.dy] at hc'
    have hx' := φ.degree_add_fanMissing P.root.edge x
    simp only [P.root.dx,true_or,ite_true] at hx'
    have hcnt := φ.degree_add_fanMissing P.root.edge z
    simp only [P.hzx,P.hzy,or_self,ite_false,Nat.add_zero] at hcnt
    have h1 := card_le_card hsub
    have h2 := card_union_le ((φ.retainedMissing univ x).erase (φ.colour P.a))
      ((commonPresent φ).erase (φ.colour P.l))
    have hax' : φ.colour P.a ∈ φ.retainedMissing univ x := mem_filter.mpr ⟨mem_univ _,hax⟩
    rw [card_erase_of_mem hax',card_erase_of_mem hl] at h2
    have := P.dz
    omega
  obtain ⟨m,hm,hzm⟩ := hex
  obtain ⟨ψ,hX,hY,hkeep,hfix,_,hz',_⟩ := quartic_exterior_swap hc P.root.edge
    P.hzx P.hzy φ hax hm (.inr hzm)
  have hR : commonPresent ψ = commonPresent φ := by
    ext c
    simp only [commonPresent,mem_filter,mem_univ,true_and]
    rw [hX c,hY c]
  have hj' : ψ.colour P.j ∈ commonPresent ψ := by rw [hR,hkeep P.j]; exact hj
  have hg' : ψ.colour P.g = ψ.colour P.l := by
    have hG : φ.colour P.g ∈ commonPresent φ := hg.symm ▸ hl
    rw [hfix P.g (fun he => (mem_filter.mp hG).2.1 (he.symm ▸ hax))
      (fun he => (mem_filter.mp hG).2.2 (he.symm ▸ hm)),hkeep P.l,hg]
  have hax' : ψ.Missing x (ψ.colour P.a) := by rw [hkeep P.a]; exact (hX _).2 hax
  have hza' : ψ.Missing z (ψ.colour P.a) := by rw [hkeep P.a]; exact hz'.2 hzm
  exact P.pivot_ready hc ψ hj' hg' hax' hza'

/-- The full residual table is impossible. -/
theorem residual_impossible (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hl : φ.colour P.l ∈ commonPresent φ)
    (hj : φ.colour P.j ∈ commonPresent φ)
    (ha : φ.colour P.a ∉ commonPresent φ) : False := by
  have hg := five_six_strong_arm_common hc P.root.edge P.root.dx P.root.dy
    P.hwx.symm P.hzx.symm P.hzy.symm P.dz φ P.a P.g ha
  rw [P.common_pair hc φ hl hj,mem_insert,mem_singleton] at hg
  rcases hg with hg | hg
  · exact P.second_case_impossible hc φ hj hl hg ha
  · exact P.first_case_impossible hc φ hl hj ha hg

end Main7A2.AuditSpecial.ResidualArms
#print axioms Main7A2.AuditSpecial.ResidualArms.pivot_ready
#print axioms Main7A2.AuditSpecial.ResidualArms.second_case_impossible
#print axioms Main7A2.AuditSpecial.ResidualArms.residual_impossible
