import Main7A2.NearOrbitSameClosed

open Main7 Finset Main7A2.AuditSpecial
namespace Main7A2.NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

/-- The same-endpoint non-tight configuration is now excluded with
no finite-orbit assumption. The full vertices and low vertices are
physically distinct except for the explicitly shared cubic t. -/
theorem no_shared_cubic_full_path (hc : SevenCritical G)
    {x y r s t : V} (hx : G.degree x = 3) (ht : G.degree t = 3)
    (hy : G.degree y = 7) (hr : G.degree r = 7) (hs : G.degree s = 7)
    (hxt : x ≠ t) (hys : y ≠ s)
    (e : G.Adj x y) (ez : G.Adj y t) (e1 : G.Adj y r)
    (e2 : G.Adj r s) (e3 : G.Adj s t) : False := by
  have hxr : x ≠ r := by intro h; rw [h,hr] at hx; omega
  have hxs : x ≠ s := by intro h; rw [h,hs] at hx; omega
  have hyt : y ≠ t := by intro h; rw [h,ht] at hy; omega
  have hrt : r ≠ t := by intro h; rw [h,ht] at hr; omega
  have hst : s ≠ t := e3.ne
  have cert : NoOrbit (decide (t = t)) (G.degree t) (G.degree t) := by
    simpa [ht] using noOrbit_same_3_3
  exact physical_path_of_certificate hc hx hy (by omega) e ez e1 e2 e3
    hxr hxs hxt hxt hys hyt hrt hrt hst cert

/-- In the pure degree domain, C centres having a common full neighbour
cannot share a cubic neighbour. This removes the repeated-identity
branch of the C--C obstruction unconditionally. -/
theorem pure_C_common_full_no_shared_cubic (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    {y s r t : V} (hyC : y ∈ clmzC G) (hsC : s ∈ clmzC G)
    (hys : y ≠ s) (hr : G.degree r = 7) (eyr : G.Adj y r)
    (ers : G.Adj r s) (eyt : G.Adj y t) (est : G.Adj s t)
    (ht : G.degree t = 3) : False := by
  obtain ⟨hy,x,z,hxz,eyx,hx,eyz,hz⟩ := (mem_clmzC G y).1 hyC
  obtain ⟨hs,_,_,_,_,_,_,_⟩ := (mem_clmzC G s).1 hsC
  have hz3 : G.degree z = 3 := by rcases hd z with h | h | h <;> omega
  by_cases h : x = t
  · exact no_shared_cubic_full_path hc hz3 ht hy hr hs (fun e => hxz (h.trans e.symm))
      hys eyz.symm eyt eyr ers est
  · exact no_shared_cubic_full_path hc hx ht hy hr hs h hys eyx.symm eyt eyr ers est

/-- The pure 3/6/7 domain now has just the distinct (3,3) finite contract. -/
theorem pure_edge_bound_of_distinct_certificate (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (c0 : NoOrbit false 3 3) :
    3 * vertexCount (V := V) + 2 ≤ edgeCount G :=
  pure_edge_bound_of_certificates hc hd c0 noOrbit_same_3_3

end Main7A2.NearOrbit
