import Main7A2.AuditFanMoveTwoColour
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem restrict_eq_twoColour {P Q : SimpleGraph V} (h : Q = P)
    (φ : ProperEdgeColouring P 7) (p q : Fin 7) :
    (φ.restrict (le_of_eq h)).twoColour p q = φ.twoColour p q := by
  subst Q
  ext u v
  constructor <;> rintro ⟨ed,hc⟩ <;> exact ⟨ed,hc⟩

/-- A genuine fan migration turns the common stem of the retained
six leaf's missing colour into a retained stem. Its strong leg
uses the other old common colour and is locked to the old five root. -/
theorem five_six_migrated_strong_arm (hc : SevenCritical G)
    {x y s w u t : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hs : G.degree s = 6) (hsx : s ≠ x)
    (hxu : x ≠ u) (hsu : s ≠ u) (hxt : x ≠ t) (hst : s ≠ t) (hyt : y ≠ t)
    (ht : G.degree t ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (l : (FanRoot G x y).Adj y s) (f : (FanRoot G x y).Adj y w)
    (j : (FanRoot G x y).Adj y u) (g : (FanRoot G x y).Adj u t)
    (hl : φ.colour l ∉ commonPresent φ) (hf : φ.colour f ∉ commonPresent φ)
    (hws : w ≠ s) (ha : φ.Missing s (φ.colour j)) :
    φ.colour g ∈ commonPresent φ ∧ φ.colour g ≠ φ.colour j ∧
      ∀ p : Fin 7, φ.Missing y p → (φ.twoColour p (φ.colour g)).Reachable t y := by
  classical
  let k := φ.colour l
  let m := φ.colour f
  let a := φ.colour j
  have hkm : m ≠ k := φ.proper f l hws
  have hkx : φ.Missing x k := by
    by_contra hn
    exact hl (mem_filter.mpr ⟨mem_univ _,hn,fun h => h l rfl⟩)
  have hmx : φ.Missing x m := by
    by_contra hn
    exact hf (mem_filter.mpr ⟨mem_univ _,hn,fun h => h f rfl⟩)
  have hxM : φ.retainedMissing univ x = {m,k} := by
    have hcount := φ.degree_add_fanMissing e x
    simp only [hx,true_or,ite_true] at hcount
    symm
    apply eq_of_subset_of_card_le
    · intro c h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl
      · simp [retainedMissing,hmx]
      · simp [retainedMissing,hkx]
    · rw [card_pair hkm]
      omega
  have hrev : FanRoot G x y = FanRoot G y x := by
    simp only [FanRoot,Sym2.eq_swap (a := x) (b := y)]
  let ρ : ProperEdgeColouring (FanRoot G y x) 7 := φ.restrict (le_of_eq hrev.symm)
  have l' : (FanRoot G y x).Adj y s := hrev ▸ l
  have hkl : ρ.colour l' = k := rfl
  have hkx' : ρ.Missing x (ρ.colour l') := by
    intro v ed he
    exact hkx ((le_of_eq hrev.symm) ed) (he.trans hkl)
  obtain ⟨ψ,hm,hfill⟩ := ρ.exists_fanMove e.symm l' hkx'
  have hrev' : FanRoot G y s = FanRoot G s y := by
    simp only [FanRoot,Sym2.eq_swap (a := y) (b := s)]
  let χ : ProperEdgeColouring (FanRoot G s y) 7 := ψ.restrict (le_of_eq hrev'.symm)
  have lnew : (FanRoot G s y).Adj y x := hrev' ▸
    (fanRoot_spoke_iff.mpr ⟨e.symm,hsx.symm⟩ : (FanRoot G y s).Adj y x)
  have jnew : (FanRoot G s y).Adj y u :=
    (fanRoot_adj_of_ne (fanRoot_adj_iff.mp j).1.symm hsu.symm j.ne.symm).symm
  have gnew : (FanRoot G s y).Adj u t :=
    fanRoot_adj_of_ne (fanRoot_adj_iff.mp g).1 hsu.symm j.ne.symm
  have hkept {u v : V} (ed : (FanRoot G x y).Adj u v) (ed' : (FanRoot G s y).Adj u v) :
      χ.colour ed' = φ.colour ed :=
    hm.colour_kept (hrev ▸ ed) (hrev'.symm ▸ ed')
  have hfill' : χ.colour lnew = k := (hfill _).trans hkl
  have hj' := hkept j jnew
  have hg' := hkept g gnew
  have hsk : χ.Missing s k := by
    have h := AuditMigration.new_leaf_missing hm l'
    intro v ed he
    exact h ((le_of_eq hrev'.symm) ed) (he.trans hkl.symm)
  have hsa : χ.Missing s a := by
    have hρa : ρ.Missing s a := fun _ ed he => ha ((le_of_eq hrev.symm) ed) he
    exact fun _ ed he => (hm.missing_away l.ne.symm hsx hρa)
      ((le_of_eq hrev'.symm) ed) he
  have hx' : χ.Missing x m := by
    intro v ed he
    by_cases hv : v = y
    · subst v
      exact hkm (he.symm.trans ((χ.symmetric ed).trans hfill'))
    · have ed' : (FanRoot G x y).Adj x v :=
        (fanRoot_adj_of_ne (fanRoot_adj_iff.mp ed).1.symm ed.ne.symm hv).symm
      exact hmx ed' ((hkept ed' ed).symm.trans he)
  have hmy (p : Fin 7) (hp : φ.Missing y p) : χ.Missing y p := by
    have hρp : ρ.Missing y p := fun _ ed he => hp ((le_of_eq hrev.symm) ed) he
    exact fun _ ed he => ((hm.missing_centre p).2 hρp) ((le_of_eq hrev'.symm) ed) he
  have hkeepL : χ.colour lnew ∉ commonPresent χ := by
    rw [hfill']
    exact fun h => (mem_filter.mp h).2.1 hsk
  have hkeepJ : χ.colour jnew ∉ commonPresent χ := by
    rw [hj']
    exact fun h => (mem_filter.mp h).2.1 hsa
  have esy := (fanRoot_adj_iff.mp l).1.symm
  have hcR := five_six_one_retained_six_no_double_arm hc esy hs hy hsu hst hyt
    (by omega : G.degree t ≤ 5) hx hsx.symm χ jnew gnew lnew hkeepJ hkeepL
  have hcM := five_six_one_retained_leg_ne hc esy hs hy hsu hst hyt
    (by omega : G.degree t ≤ 5) hx hsx.symm χ jnew gnew lnew hkeepJ hkeepL hx'
  have hga : φ.colour g ≠ a := fun h => (mem_filter.mp hcR).2.1
    (by rw [hg',h]; exact hsa)
  have hgk : φ.colour g ≠ k := fun h => (mem_filter.mp hcR).2.1
    (by rw [hg',h]; exact hsk)
  have hgm : φ.colour g ≠ m := fun h => hcM (hg'.trans h)
  have hgR : φ.colour g ∈ commonPresent φ := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro h
      have hmem : φ.colour g ∈ φ.retainedMissing univ x := by simp [retainedMissing,h]
      rw [hxM] at hmem
      simp only [mem_insert,mem_singleton] at hmem
      exact hmem.elim hgm hgk
    · intro h
      exact (mem_filter.mp hcR).2.2 (hg'.symm ▸ hmy _ h)
  refine ⟨hgR,hga,?_⟩
  intro p hp
  have hpk : p ≠ k := fun h => hp l h.symm
  have hzL := five_six_strong_leg_link_y hc esy hs hy hsu hst hyt ht χ jnew gnew hkeepJ (hmy p hp)
  rw [hg'] at hzL
  have hχ := restrict_eq_twoColour hrev'.symm ψ p (φ.colour g)
  have hρ := restrict_eq_twoColour hrev.symm φ p (φ.colour g)
  have heq := fanMove_twoColour_eq hm l' hfill (by rw [hkl]; exact hpk) (by rw [hkl]; exact hgk)
  change (χ.twoColour p (φ.colour g)).Reachable t y at hzL
  rw [show χ.twoColour p (φ.colour g) = φ.twoColour p (φ.colour g) from
    hχ.trans (heq.symm.trans hρ)] at hzL
  exact hzL

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_migrated_strong_arm
