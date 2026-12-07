import Main7A2.AuditR101TwoStrongCommonLock
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.TwoStrongCommonRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y h q : V} (R : TwoStrongCommonRoot G x y h q)
include R

theorem fan_form (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y q) (l : (FanRoot G x y).Adj y h)
    (hf : φ.colour f ∈ commonPresent φ) :
    ∃ c ∈ commonPresent φ, φ.Missing h c ∧ c ≠ φ.colour f ∧
      φ.Missing x (φ.colour l) ∧
      ∀ w, G.Adj y w → w ≠ x → w ≠ h → w ≠ q → ∀ z, z ≠ x → z ≠ y →
        G.degree z ≤ 4 → ∀ g : (FanRoot G x y).Adj w z, φ.colour g = φ.colour f := by
  classical
  obtain ⟨ha,⟨c,hcR,hhc⟩,hcase⟩ := R.saturated hc φ f hf
  have hfc : φ.colour f ≠ c := by
    rcases hcase c hcR hhc with hh | ⟨w,z,ew,hwx,hwh,hwq,hzx,hzy,hz,g,hg⟩
    · exact hh
    · exact False.elim (R.arm_not_six_missing hc φ f hf hcR hhc ew hwx hwh hwq hzx hzy hz g hg)
  have hpair : commonPresent φ = {c,φ.colour f} := by
    have hh := commonPresent_card hc R.edge φ
    rw [R.dx,R.dy] at hh
    symm
    apply eq_of_subset_of_card_le
    · intro a ha'
      simp only [mem_insert,mem_singleton] at ha'
      rcases ha' with rfl | rfl
      · exact hcR
      · exact hf
    · rw [card_pair hfc.symm]
      omega
  have hhq : h ≠ q := by
    intro he
    have hd := R.dh
    rw [he,R.dq] at hd
    omega
  have hL : φ.colour l ∉ commonPresent φ := by
    rw [hpair,mem_insert,mem_singleton]
    intro he
    rcases he with he | he
    · exact hhc l.symm ((φ.symmetric l.symm).trans he)
    · exact φ.proper l f hhq he
  have hlx : φ.Missing x (φ.colour l) := by
    by_contra hn
    exact hL (mem_filter.mpr ⟨mem_univ _,hn,fun h => h l rfl⟩)
  refine ⟨c,hcR,hhc,hfc.symm,hlx,?_⟩
  intro w ew hwx hwh hwq z hzx hzy hz g
  have h := ha w ew hwx hwh hwq z hzx hzy hz g
  rw [hpair,mem_insert,mem_singleton] at h
  exact h.resolve_left (R.arm_not_six_missing hc φ f hf hcR hhc ew hwx hwh hwq hzx hzy hz g)

/-- If the third stem is retained, the other six stem cannot
also be retained. This uses a genuine re-root, not an independent
table at the new deleted edge. -/
theorem not_both_retained (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y q) (l : (FanRoot G x y).Adj y h)
    (hf : φ.colour f ∉ commonPresent φ) (hl : φ.colour l ∉ commonPresent φ) : False := by
  classical
  have hfx : φ.Missing x (φ.colour f) := by
    by_contra hn
    exact hf (mem_filter.mpr ⟨mem_univ _,hn,fun h => h f rfl⟩)
  have hlx : φ.Missing x (φ.colour l) := by
    by_contra hn
    exact hl (mem_filter.mpr ⟨mem_univ _,hn,fun h => h l rfl⟩)
  have hhq : h ≠ q := by
    intro he
    have hd := R.dh
    rw [he,R.dq] at hd
    omega
  obtain ⟨a,ha⟩ := six_missing_singleton R.edge R.dh R.hx R.eh.ne.symm φ
  have haH : φ.Missing h a := by
    have hh : a ∈ φ.retainedMissing univ h := by rw [ha]; simp
    exact (mem_filter.mp hh).2
  have haR := five_six_retained_six_missing hc R.edge R.dx R.dy R.dh R.hx φ l hl haH
  have haf : a ≠ φ.colour f := fun he => hf (he ▸ haR)
  have hrev : FanRoot G x y = FanRoot G y x := by
    simp only [FanRoot,Sym2.eq_swap (a := x) (b := y)]
  let ρ : ProperEdgeColouring (FanRoot G y x) 7 := φ.restrict (le_of_eq hrev.symm)
  let l' : (FanRoot G y x).Adj y h := hrev ▸ l
  let f' : (FanRoot G y x).Adj y q := hrev ▸ f
  have hl' : ρ.Missing x (ρ.colour l') := by
    intro w e he
    exact hlx ((le_of_eq hrev.symm) e) he
  obtain ⟨ψ,hm,hfill⟩ := ρ.exists_fanMove R.edge.symm l' hl'
  let R' : TwoStrongCommonRoot G h y x q :=
    { edge := R.eh.symm
      dx := R.dh
      dy := R.dy
      dh := R.dx
      eh := R.edge.symm
      hx := R.hx.symm
      dq := R.dq
      eq := R.eq
      qx := hhq.symm
      arms := fun w ew hwh hwx hwq => by
        obtain ⟨hw7,z,hzx,hzy,ez,hz⟩ := R.arms w ew hwx hwh hwq
        have hzh : z ≠ h := by
          intro he
          rw [he,R.dh] at hz
          omega
        exact ⟨hw7,z,hzh,hzy,ez,hz⟩ }
  let j : (FanRoot G y h).Adj y q := fanRoot_spoke_iff.mpr ⟨R.eq,hhq.symm⟩
  let k : (FanRoot G y h).Adj y x := fanRoot_spoke_iff.mpr ⟨R.edge.symm,R.hx.symm⟩
  have hj : ψ.colour j = φ.colour f := hm.colour_kept f' j
  have hk : ψ.colour k = φ.colour l := hfill k
  have hnot : ¬ ψ.Missing h (ψ.colour j) := by
    intro hmissing
    have hpres : ¬ φ.Missing h (φ.colour f) := by
      intro hmiss
      have hh : φ.colour f ∈ φ.retainedMissing univ h := mem_filter.mpr ⟨mem_univ _,hmiss⟩
      rw [ha,mem_singleton] at hh
      exact haf hh.symm
    obtain ⟨v,e,he⟩ := φ.exists_colour_of_not_missing hpres
    have hvy : v ≠ y := by
      intro hev
      subst v
      exact φ.proper l f hhq ( (φ.symmetric e.symm).trans he )
    let ee : (FanRoot G y x).Adj h v := hrev ▸ e
    let en : (FanRoot G y h).Adj h v := (fanRoot_adj_of_ne (fanRoot_adj_iff.mp e).1.symm hvy e.ne.symm).symm
    exact hmissing en ((hm.colour_kept ee en).trans (he.trans hj.symm))
  have hrev' : FanRoot G y h = FanRoot G h y := by
    simp only [FanRoot,Sym2.eq_swap (a := y) (b := h)]
  let χ : ProperEdgeColouring (FanRoot G h y) 7 := ψ.restrict (le_of_eq hrev'.symm)
  let j' : (FanRoot G h y).Adj y q := hrev' ▸ j
  let k' : (FanRoot G h y).Adj y x := hrev' ▸ k
  have hjR : χ.colour j' ∈ commonPresent χ := by
    refine mem_filter.mpr ⟨mem_univ _,?_,fun h => h j' rfl⟩
    intro h
    apply hnot
    intro v e he
    exact h (hrev' ▸ e) he
  obtain ⟨c,hcR,hcX,hcj,_,_⟩ := R'.fan_form hc χ j' k' hjR
  have hcold : φ.Missing x c := by
    by_contra hn
    obtain ⟨v,e,he⟩ := φ.exists_colour_of_not_missing hn
    have hvy : v ≠ y := by
      intro he'
      subst v
      exact (fanRoot_adj_iff.mp e).2 rfl
    let ee : (FanRoot G y x).Adj x v := hrev ▸ e
    let en : (FanRoot G y h).Adj x v := fanRoot_adj_of_ne (fanRoot_adj_iff.mp e).1 R.edge.ne R.hx.symm
    have hcol : ψ.colour en = φ.colour e := hm.colour_kept ee en
    exact hcX (hrev' ▸ en) (hcol.trans he)
  have hcx : ¬ χ.Missing y c := (mem_filter.mp hcR).2.2
  -- The former root x has retained all old edges and gained xy;
  -- only its two former vacancies were the distinct colours of f and l.
  have hcard := φ.degree_add_fanMissing R.edge x
  simp only [R.dx,true_or,ite_true] at hcard
  have hfl : φ.colour f ≠ φ.colour l := φ.proper f l hhq.symm
  have hset : φ.retainedMissing univ x = {φ.colour f,φ.colour l} := by
    symm
    apply eq_of_subset_of_card_le
    · intro m hm'
      simp only [mem_insert,mem_singleton] at hm'
      rcases hm' with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _,hfx⟩
      · exact mem_filter.mpr ⟨mem_univ _,hlx⟩
    · rw [card_pair hfl]
      omega
  have hcc : c ∈ φ.retainedMissing univ x := mem_filter.mpr ⟨mem_univ _,hcold⟩
  rw [hset,mem_insert,mem_singleton] at hcc
  rcases hcc with he | he
  · have hf' : c = χ.colour j' := he.trans hj.symm
    exact hcj hf'
  · exact hcX k'.symm ((χ.symmetric k'.symm).trans (hk.trans he.symm))

end Main7A2.AuditSpecial.TwoStrongCommonRoot
#print axioms Main7A2.AuditSpecial.TwoStrongCommonRoot.fan_form
#print axioms Main7A2.AuditSpecial.TwoStrongCommonRoot.not_both_retained
