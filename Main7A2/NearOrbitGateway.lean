import Main7A2.NearOrbitLift

open Main7 Finset Main7A2.AuditSpecial
namespace Main7A2.NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

/-- No global order bound on G. The only finite hypothesis is the
no-orbit result for its two endpoint degrees and actual identity. -/
theorem physical_path_of_certificate (hc : SevenCritical G)
    {x y r s t z : V} (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hz : G.degree z ≤ 5) (e : G.Adj x y) (ez : G.Adj y z)
    (e1 : G.Adj y r) (e2 : G.Adj r s) (e3 : G.Adj s t)
    (hxr : x ≠ r) (hxs : x ≠ s) (hxt : x ≠ t) (hxz : x ≠ z)
    (hys : y ≠ s) (hyt : y ≠ t) (hrt : r ≠ t)
    (hrz : r ≠ z) (hsz : s ≠ z)
    (cert : NoOrbit (decide (z = t)) (G.degree z) (G.degree t)) : False := by
  have hxy := e.ne
  have hyr := e1.ne
  have hrs := e2.ne
  have hst := e3.ne
  have hyz := ez.ne
  have fz := (fanRoot_adj_of_ne ez.symm hxz.symm hyz.symm).symm
  have f1 := (fanRoot_adj_of_ne e1.symm hxr.symm hyr.symm).symm
  have f2 := fanRoot_adj_of_ne e2 hxr.symm hyr.symm
  have f3 := (fanRoot_adj_of_ne e3.symm hxt.symm hyt.symm).symm
  by_cases hzt : z = t
  · subst z
    have cert' : NoOrbit true (G.degree t) (G.degree t) := by simpa using cert
    let v : I → V := ![x,y,r,s,t,t]
    have hi : ∀ i ∈ active true, ∀ j ∈ active true, v i = v j → i = j := by
      intro i hi j hj h
      fin_cases i <;> fin_cases j <;> simp_all [active,v]
    let F : Frame G true (G.degree t) (G.degree t) :=
      ⟨v,hi,e,fz,f1,f2,f3,hx,hy,rfl,rfl,hz⟩
    exact F.impossible_of_noOrbit hc cert'
  · have cert' : NoOrbit false (G.degree z) (G.degree t) := by simpa [hzt] using cert
    let v : I → V := ![x,y,r,s,t,z]
    have hi : ∀ i ∈ active false, ∀ j ∈ active false, v i = v j → i = j := by
      intro i hi j hj h
      fin_cases i <;> fin_cases j <;> simp_all [active,v]
    let F : Frame G false (G.degree z) (G.degree t) :=
      ⟨v,hi,e,fz,f1,f2,f3,hx,hy,rfl,rfl,hz⟩
    exact F.impossible_of_noOrbit hc cert'

/-- Exactly the two identity cases in the checked (3,3) orbit. -/
theorem pure_clean_C_exclusive_of_certificates (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (c0 : NoOrbit false 3 3) (c1 : NoOrbit true 3 3) :
    PureCleanCExclusive G := by
  intro w a b hw hclean ewa ewb ha hb
  by_contra hab
  obtain ⟨ha7,x,z,hxz,eax,hx,eaz,hz⟩ := (mem_clmzC G a).1 ha
  obtain ⟨hb7,u,v,huv,ebu,hu,ebv,hv⟩ := (mem_clmzC G b).1 hb
  have hz3 : G.degree z = 3 := by rcases hd z with h | h | h <;> omega
  have hv3 : G.degree v = 3 := by rcases hd v with h | h | h <;> omega
  obtain ⟨t,ht,ebt,hxt⟩ : ∃ t : V, G.degree t = 3 ∧ G.Adj b t ∧ x ≠ t := by
    by_cases h : x = u
    · exact ⟨v,hv3,ebv,fun e => huv (h.symm.trans e)⟩
    · exact ⟨u,hu,ebu,h⟩
  have hxr : x ≠ w := by intro h; rw [h,hw] at hx; omega
  have hxs : x ≠ b := by intro h; rw [h,hb7] at hx; omega
  have hyt : a ≠ t := by intro h; rw [← h,ha7] at ht; omega
  have hrt : w ≠ t := by intro h; rw [← h,hw] at ht; omega
  have hrz : w ≠ z := by intro h; rw [← h,hw] at hz3; omega
  have hsz : b ≠ z := by intro h; rw [← h,hb7] at hz3; omega
  have cert : NoOrbit (decide (z = t)) (G.degree z) (G.degree t) := by
    rw [hz3,ht]
    by_cases h : z = t
    · simpa [h] using c1
    · simpa [h] using c0
  exact physical_path_of_certificate hc hx ha7 hz eax.symm eaz ewa.symm ewb ebt
    hxr hxs hxt hxz hab hyt hrt hrz hsz cert

theorem pure_edge_bound_of_certificates (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (c0 : NoOrbit false 3 3) (c1 : NoOrbit true 3 3) :
    3 * vertexCount (V := V) + 2 ≤ edgeCount G :=
  pure_edge_bound_of_C_exclusive hc hd (pure_clean_C_exclusive_of_certificates hc hd c0 c1)

/-- All possible second low degrees in A--C are covered by the three
finite certificates. Degree two cannot be a second low neighbour
of a cubic's full endpoint. -/
theorem donor_no_C_of_certificates (hc : SevenCritical G)
    (c3 : NoOrbit false 3 2) (c4 : NoOrbit false 4 2) (c5 : NoOrbit false 5 2)
    {d y : V} (hd : d ∈ donorSet G) (edy : G.Adj d y) : y ∉ clmzC G := by
  intro hyC
  obtain ⟨hy,x,z,hxz,eyx,hx,eyz,hz⟩ := (mem_clmzC G y).1 hyC
  obtain ⟨_,_,a,ha,hda⟩ := (mem_donorSet G d).1 hd
  obtain ⟨t,ht,eta⟩ := (mem_parentSet G a).1 ha
  have hd7 := (donor_degree_seven_and_no_low_neighbour hc hd).1
  have ha7 := parent_degree G hc ha
  have hmin := critical_min_degree_two G hc z
  have hz2 : G.degree z ≠ 2 := by
    intro hz'
    obtain ⟨φ⟩ := hc.edge_deletion_seven_colour eyz.symm
    have h := tight_root_neighbour_degree_eq hc.no_seven_colour hz' hy eyz.symm eyx hxz.symm φ
    omega
  have hya : y ≠ a := by
    intro he
    have hne : t ≠ x := by intro h; rw [h,hx] at ht; omega
    obtain ⟨φ⟩ := hc.edge_deletion_seven_colour eta
    have h := tight_root_neighbour_degree_eq hc.no_seven_colour ht ha7 eta
      (show G.Adj a x from he ▸ eyx) hne φ
    omega
  have hxr : x ≠ d := by intro h; rw [h,hd7] at hx; omega
  have hxs : x ≠ a := by intro h; rw [h,ha7] at hx; omega
  have hxt : x ≠ t := by intro h; rw [h,ht] at hx; omega
  have hyt : y ≠ t := by intro h; rw [h,ht] at hy; omega
  have hrt : d ≠ t := by intro h; rw [h,ht] at hd7; omega
  have hrz : d ≠ z := by intro h; rw [← h,hd7] at hz; omega
  have hsz : a ≠ z := by intro h; rw [← h,ha7] at hz; omega
  have hzt : z ≠ t := fun h => hz2 (h ▸ ht)
  have cert : NoOrbit (decide (z = t)) (G.degree z) (G.degree t) := by
    simp only [hzt,decide_false,ht]
    have hh : G.degree z = 3 ∨ G.degree z = 4 ∨ G.degree z = 5 := by omega
    rcases hh with h | h | h
    · simpa [h] using c3
    · simpa [h] using c4
    · simpa [h] using c5
  exact physical_path_of_certificate hc hx hy hz eyx.symm eyz edy.symm hda eta.symm
    hxr hxs hxt hxz hya hyt hrt hrz hsz cert

theorem donor_special_separation_of_certificates (hc : SevenCritical G)
    (c3 : NoOrbit false 3 2) (c4 : NoOrbit false 4 2) (c5 : NoOrbit false 5 2) :
    DonorSpecialSeparation G := by
  intro d hd w e
  exact ⟨donor_no_B hc hd e,donor_no_C_of_certificates hc c3 c4 c5 hd e⟩

end Main7A2.NearOrbit
