import Main7A2.CollabFourteenPhysicalRows
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The complete two-degree-two, cubic-containing branch is incompatible
with six-criticality, by the exact fourteen-vertex colour certificate. -/
theorem two_cubic_impossible (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {a : V} (ha : G.degree a=3) : False := by
  classical
  obtain ⟨b,r,s,c,d,hb,eb,hWs,hrs,hRs,hcC,hdC,hcd,hrc,hsd,hbc,hrows,hcrows⟩ :=
    two_cubic_missing_clean hc h2 hQ ha
  obtain ⟨_,hC,_⟩ := two_cubic_population hc h2 hQ ha
  have hn := (two_cubic_five_count hc h2 hQ ha).2
  obtain ⟨u,v,huv,hA⟩ := card_eq_two.mp h2
  have hu2 : G.degree u=2 := (mem_degreeClass G u 2).1 (by rw [hA]; simp)
  have hv2 : G.degree v=2 := (mem_degreeClass G v 2).1 (by rw [hA]; simp)
  obtain ⟨p,p',hpp',hNu⟩ := card_eq_two.mp (show (G.neighborFinset u).card=2 by
    rw [G.card_neighborFinset_eq_degree,hu2])
  obtain ⟨t,t',htt',hNv⟩ := card_eq_two.mp (show (G.neighborFinset v).card=2 by
    rw [G.card_neighborFinset_eq_degree,hv2])
  have ep : G.Adj u p := (G.mem_neighborFinset u p).1 (by rw [hNu]; simp)
  have ep' : G.Adj u p' := (G.mem_neighborFinset u p').1 (by rw [hNu]; simp)
  have et : G.Adj v t := (G.mem_neighborFinset v t).1 (by rw [hNv]; simp)
  have et' : G.Adj v t' := (G.mem_neighborFinset v t').1 (by rw [hNv]; simp)
  have hPset : TwoSupports G={p,p',t,t'} := by
    ext w
    simp [TwoSupports,hA,hNu,hNv] <;> tauto
  have hdC' : d∈(CleanSix G).erase c := mem_erase.mpr ⟨hcd.symm,hdC⟩
  have hrest : (((CleanSix G).erase c).erase d).card=2 := by
    rw [card_erase_of_mem hdC',card_erase_of_mem hcC,hC]
  obtain ⟨k,l,hkl,hklC⟩ := card_eq_two.mp hrest
  have hk : k∈((CleanSix G).erase c).erase d := by rw [hklC]; simp
  have hl : l∈((CleanSix G).erase c).erase d := by rw [hklC]; simp
  have hkC := (mem_erase.mp (mem_erase.mp hk).2).2
  have hlC := (mem_erase.mp (mem_erase.mp hl).2).2
  have hCset : CleanSix G={c,d,k,l} := by
    calc
      _ = insert c ((CleanSix G).erase c) := (insert_erase hcC).symm
      _ = insert c (insert d (((CleanSix G).erase c).erase d)) := by rw [insert_erase hdC']
      _ = _ := by rw [hklC]
  have hrR : r∈activeSix G := by rw [hRs]; simp
  have hsR : s∈activeSix G := by rw [hRs]; simp
  have hnrc : ¬G.Adj r c := (mem_filter.mp (show c∈(CleanSix G).filter (fun x => ¬G.Adj r x) by rw [hrc]; simp)).2
  have hnsd : ¬G.Adj s d := (mem_filter.mp (show d∈(CleanSix G).filter (fun x => ¬G.Adj s x) by rw [hsd]; simp)).2
  have hnkb : ¬G.Adj k b := by
    intro e
    have hh : k∈(CleanSix G).filter (G.Adj b) := mem_filter.mpr ⟨hkC,e.symm⟩
    rw [hbc] at hh
    rcases mem_insert.mp hh with h|h
    · exact (mem_erase.mp (mem_erase.mp hk).2).1 h
    · exact (mem_erase.mp hk).1 (mem_singleton.mp h)
  have hnlb : ¬G.Adj l b := by
    intro e
    have hh : l∈(CleanSix G).filter (G.Adj b) := mem_filter.mpr ⟨hlC,e.symm⟩
    rw [hbc] at hh
    rcases mem_insert.mp hh with h|h
    · exact (mem_erase.mp (mem_erase.mp hl).2).1 h
    · exact (mem_erase.mp hl).1 (mem_singleton.mp h)
  let dec : Fin 14 → V := fun i =>
    match i.val with
    | 0 => u
    | 1 => v
    | 2 => p
    | 3 => p'
    | 4 => t
    | 5 => t'
    | 6 => c
    | 7 => d
    | 8 => k
    | 9 => l
    | 10 => r
    | 11 => s
    | 12 => a
    | _ => b
  have hsurj : Function.Surjective dec := by
    intro x
    rcases two_cubic_cover hc h2 hQ ha hWs x with hx|rfl|rfl|hx|hx|hx
    · have hh := (mem_degreeClass G x 2).2 hx
      rw [hA] at hh
      simp only [mem_insert,mem_singleton] at hh
      rcases hh with rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · exact ⟨12,rfl⟩
    · exact ⟨13,rfl⟩
    · rw [hPset] at hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
      · exact ⟨5,rfl⟩
    · rw [hCset] at hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl
      · exact ⟨6,rfl⟩
      · exact ⟨7,rfl⟩
      · exact ⟨8,rfl⟩
      · exact ⟨9,rfl⟩
    · rw [hRs] at hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact ⟨10,rfl⟩
      · exact ⟨11,rfl⟩
  have hbij := (Fintype.bijective_iff_surjective_and_card dec).2 ⟨hsurj,by rw [Fintype.card_fin,hn]⟩
  have hneigh (i : Fin 14) (w : V) (hw : G.Adj (dec i) w) :
      ∃ j : Fin 14, dec j=w ∧ FourteenTable.allowed i j=true := by
    fin_cases i
    · change G.Adj u w at hw
      have hm := (G.mem_neighborFinset u w).mpr hw
      rw [hNu] at hm
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact ⟨2,rfl,by decide⟩
      · exact ⟨3,rfl,by decide⟩
    · change G.Adj v w at hw
      have hm := (G.mem_neighborFinset v w).mpr hw
      rw [hNv] at hm
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact ⟨4,rfl,by decide⟩
      · exact ⟨5,rfl,by decide⟩
    · change G.Adj p w at hw
      have hh := two_cubic_owner_support_row hc h2 hQ ha hb hWs hu2 ep ((G.mem_neighborFinset p w).mpr hw)
      rw [hCset,hNu] at hh
      simp only [mem_insert,mem_union,mem_erase,mem_singleton] at hh
      have hm : w=u ∨ w=p' ∨ w=c ∨ w=d ∨ w=k ∨ w=l := by tauto
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0,rfl,by decide⟩
      · exact ⟨3,rfl,by decide⟩
      · exact ⟨6,rfl,by decide⟩
      · exact ⟨7,rfl,by decide⟩
      · exact ⟨8,rfl,by decide⟩
      · exact ⟨9,rfl,by decide⟩
    · change G.Adj p' w at hw
      have hh := two_cubic_owner_support_row hc h2 hQ ha hb hWs hu2 ep' ((G.mem_neighborFinset p' w).mpr hw)
      rw [hCset,hNu] at hh
      simp only [mem_insert,mem_union,mem_erase,mem_singleton] at hh
      have hm : w=u ∨ w=p ∨ w=c ∨ w=d ∨ w=k ∨ w=l := by tauto
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0,rfl,by decide⟩
      · exact ⟨2,rfl,by decide⟩
      · exact ⟨6,rfl,by decide⟩
      · exact ⟨7,rfl,by decide⟩
      · exact ⟨8,rfl,by decide⟩
      · exact ⟨9,rfl,by decide⟩
    · change G.Adj t w at hw
      have hh := two_cubic_owner_support_row hc h2 hQ ha hb hWs hv2 et ((G.mem_neighborFinset t w).mpr hw)
      rw [hCset,hNv] at hh
      simp only [mem_insert,mem_union,mem_erase,mem_singleton] at hh
      have hm : w=v ∨ w=t' ∨ w=c ∨ w=d ∨ w=k ∨ w=l := by tauto
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1,rfl,by decide⟩
      · exact ⟨5,rfl,by decide⟩
      · exact ⟨6,rfl,by decide⟩
      · exact ⟨7,rfl,by decide⟩
      · exact ⟨8,rfl,by decide⟩
      · exact ⟨9,rfl,by decide⟩
    · change G.Adj t' w at hw
      have hh := two_cubic_owner_support_row hc h2 hQ ha hb hWs hv2 et' ((G.mem_neighborFinset t' w).mpr hw)
      rw [hCset,hNv] at hh
      simp only [mem_insert,mem_union,mem_erase,mem_singleton] at hh
      have hm : w=v ∨ w=t ∨ w=c ∨ w=d ∨ w=k ∨ w=l := by tauto
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1,rfl,by decide⟩
      · exact ⟨4,rfl,by decide⟩
      · exact ⟨6,rfl,by decide⟩
      · exact ⟨7,rfl,by decide⟩
      · exact ⟨8,rfl,by decide⟩
      · exact ⟨9,rfl,by decide⟩
    · change G.Adj c w at hw
      have hh := (G.mem_neighborFinset c w).mpr hw
      rw [two_cubic_clean_exact hc h2 hQ ha hb hcC (hcrows c hcC),hPset,hRs] at hh
      simp only [mem_union,mem_insert,mem_filter,mem_singleton] at hh
      have hn : w≠r := by intro he; subst w; exact hnrc hw.symm
      have hm : w=p ∨ w=p' ∨ w=t ∨ w=t' ∨ w=s ∨ w=b := by tauto
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨2,rfl,by decide⟩
      · exact ⟨3,rfl,by decide⟩
      · exact ⟨4,rfl,by decide⟩
      · exact ⟨5,rfl,by decide⟩
      · exact ⟨11,rfl,by decide⟩
      · exact ⟨13,rfl,by decide⟩
    · change G.Adj d w at hw
      have hh := (G.mem_neighborFinset d w).mpr hw
      rw [two_cubic_clean_exact hc h2 hQ ha hb hdC (hcrows d hdC),hPset,hRs] at hh
      simp only [mem_union,mem_insert,mem_filter,mem_singleton] at hh
      have hn : w≠s := by intro he; subst w; exact hnsd hw.symm
      have hm : w=p ∨ w=p' ∨ w=t ∨ w=t' ∨ w=r ∨ w=b := by tauto
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨2,rfl,by decide⟩
      · exact ⟨3,rfl,by decide⟩
      · exact ⟨4,rfl,by decide⟩
      · exact ⟨5,rfl,by decide⟩
      · exact ⟨10,rfl,by decide⟩
      · exact ⟨13,rfl,by decide⟩
    · change G.Adj k w at hw
      have hh := (G.mem_neighborFinset k w).mpr hw
      rw [two_cubic_clean_exact hc h2 hQ ha hb hkC (hcrows k hkC),hPset,hRs] at hh
      simp only [mem_union,mem_insert,mem_filter,mem_singleton] at hh
      have hn : w≠b := by intro he; subst w; exact hnkb hw
      have hm : w=p ∨ w=p' ∨ w=t ∨ w=t' ∨ w=r ∨ w=s := by tauto
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨2,rfl,by decide⟩
      · exact ⟨3,rfl,by decide⟩
      · exact ⟨4,rfl,by decide⟩
      · exact ⟨5,rfl,by decide⟩
      · exact ⟨10,rfl,by decide⟩
      · exact ⟨11,rfl,by decide⟩
    · change G.Adj l w at hw
      have hh := (G.mem_neighborFinset l w).mpr hw
      rw [two_cubic_clean_exact hc h2 hQ ha hb hlC (hcrows l hlC),hPset,hRs] at hh
      simp only [mem_union,mem_insert,mem_filter,mem_singleton] at hh
      have hn : w≠b := by intro he; subst w; exact hnlb hw
      have hm : w=p ∨ w=p' ∨ w=t ∨ w=t' ∨ w=r ∨ w=s := by tauto
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨2,rfl,by decide⟩
      · exact ⟨3,rfl,by decide⟩
      · exact ⟨4,rfl,by decide⟩
      · exact ⟨5,rfl,by decide⟩
      · exact ⟨10,rfl,by decide⟩
      · exact ⟨11,rfl,by decide⟩
    · change G.Adj r w at hw
      have hh := two_cubic_active_row hc h2 hQ ha hWs hrR ((G.mem_neighborFinset r w).mpr hw)
      rw [hCset,hRs] at hh
      simp only [mem_insert,mem_union,mem_erase,mem_singleton] at hh
      have hn : w≠c := by intro he; subst w; exact hnrc hw
      have hm : w=d ∨ w=k ∨ w=l ∨ w=s ∨ w=a ∨ w=b := by tauto
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨7,rfl,by decide⟩
      · exact ⟨8,rfl,by decide⟩
      · exact ⟨9,rfl,by decide⟩
      · exact ⟨11,rfl,by decide⟩
      · exact ⟨12,rfl,by decide⟩
      · exact ⟨13,rfl,by decide⟩
    · change G.Adj s w at hw
      have hh := two_cubic_active_row hc h2 hQ ha hWs hsR ((G.mem_neighborFinset s w).mpr hw)
      rw [hCset,hRs] at hh
      simp only [mem_insert,mem_union,mem_erase,mem_singleton] at hh
      have hn : w≠d := by intro he; subst w; exact hnsd hw
      have hm : w=c ∨ w=k ∨ w=l ∨ w=r ∨ w=a ∨ w=b := by tauto
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨6,rfl,by decide⟩
      · exact ⟨8,rfl,by decide⟩
      · exact ⟨9,rfl,by decide⟩
      · exact ⟨10,rfl,by decide⟩
      · exact ⟨12,rfl,by decide⟩
      · exact ⟨13,rfl,by decide⟩
    · change G.Adj a w at hw
      have hh := (G.mem_neighborFinset a w).mpr hw
      rw [two_cubic_a_exact hc h2 hQ ha hb eb,hRs] at hh
      simp only [mem_insert,mem_union,mem_singleton] at hh
      have hm : w=r ∨ w=s ∨ w=b := by tauto
      rcases hm with rfl | rfl | rfl
      · exact ⟨10,rfl,by decide⟩
      · exact ⟨11,rfl,by decide⟩
      · exact ⟨13,rfl,by decide⟩
    · change G.Adj b w at hw
      have hh := (G.mem_neighborFinset b w).mpr hw
      rw [two_cubic_b_exact hc h2 hQ ha hb eb hcd hbc hrows,hRs] at hh
      simp only [mem_insert,mem_union,mem_singleton] at hh
      have hm : w=c ∨ w=d ∨ w=r ∨ w=s ∨ w=a := by tauto
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact ⟨6,rfl,by decide⟩
      · exact ⟨7,rfl,by decide⟩
      · exact ⟨10,rfl,by decide⟩
      · exact ⟨11,rfl,by decide⟩
      · exact ⟨12,rfl,by decide⟩
  let e := Equiv.ofBijective dec hbij
  apply hc.no_six_colour
  apply FourteenTable.colour_of_labels e.symm.toEmbedding
  intro x y exy
  have h : G.Adj (dec (e.symm x)) (dec (e.symm y)) := by
    change G.Adj (e (e.symm x)) (e (e.symm y))
    simpa only [Equiv.apply_symm_apply] using exy
  obtain ⟨j,hj,hcol⟩ := hneigh (e.symm x) (dec (e.symm y)) h
  have he := hbij.1 hj
  change FourteenTable.allowed (e.symm x) (e.symm y)=true
  simpa only [he] using hcol

end Main7A2.Collab
#print axioms Main7A2.Collab.two_cubic_impossible
