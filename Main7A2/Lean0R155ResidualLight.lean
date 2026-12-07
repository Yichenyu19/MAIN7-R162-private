import Main7A2.Lean0R155RootSelection
import Main7A2.Lean0R155PairHost
import Main7A2.Lean2R152ResidualProfile
import Main7A2.Lean2R153AllFullRows

open Finset Main7 Main7A2.Lean2R143
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.Lean0R155
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The zero-six residual needs only its full column cap.
Neither the quartic shared-support bound nor the triangle geometry
is assumed; choose a suitable exposed root instead. -/
theorem zero_six_residual_of_column_cap (density : KernelLight.BoundedDensity.{u})
    (hc : SevenCritical G) (hS : defectSum G=2)
    (x : V) (dx : G.degree x=5)
    (hfive : ∀ v, G.degree v=5 → v=x)
    (hmin : ∀ v, 4≤G.degree v)
    (hk : (univ.filter (fun v : V => G.degree v=4)).card=3)
    (hw : (univ.filter (fun v : V => G.degree v=6)).card=0)
    (hxfull : ∀ q, G.Adj x q → G.degree q=7)
    (hcap : ∀ q, G.degree q=7 →
      ((univ.filter (fun v : V => G.degree v≤5)).filter (G.Adj q)).card≤2) : False := by
  classical
  obtain ⟨a,b,c,hax,hab,hac,hbc,hxb,hxc,da,db,dc,hn,he,hQ,hother⟩ :=
    Main7A2.Lean2R152.residual_named_profile hc hS x dx hfive hmin hk hw
  have hfull := Main7A2.Lean2R153.zero_six_all_low_full hc x dx hfive hmin hw hxfull
  let N := G.neighborFinset
  have noTriple (i j k : V) (di : G.degree i≤5) (dj : G.degree j≤5) (dk : G.degree k≤5)
      (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
      ∀ q∈N i, q∈N j → q∉N k := by
    intro q hi hj hkk
    let S := (univ.filter (fun v : V => G.degree v≤5)).filter (G.Adj q)
    have hsub : ({i,j,k}:Finset V)⊆S := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,di⟩,((G.mem_neighborFinset _ q).1 hi).symm⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dj⟩,((G.mem_neighborFinset _ q).1 hj).symm⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dk⟩,((G.mem_neighborFinset _ q).1 hkk).symm⟩
    have h := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hij,hik]),card_pair hjk] at h
    have hq7 := hfull i di q ((G.mem_neighborFinset i q).1 hi)
    have h2 : S.card≤2 := hcap q hq7
    omega
  have ha : (N a).card=4 := by simp [N,da]
  have hb : (N b).card=4 := by simp [N,db]
  have hcc : (N c).card=4 := by simp [N,dc]
  have hx : (N x).card=5 := by simp [N,dx]
  rcases choose_exposed_row (N a) (N b) (N c) (N x) ha hb hcc hx
    (noTriple a b c (by omega) (by omega) (by omega) hab hac hbc)
    (noTriple a b x (by omega) (by omega) (by omega) hab hax hxb.symm)
    (noTriple a c x (by omega) (by omega) (by omega) hac hax hxc.symm)
    (noTriple b c x (by omega) (by omega) (by omega) hbc hxb.symm hxc.symm)
    with h|h|h
  · exact exposed_host_pair_impossible density hc hS a x b c hax hab hac hbc hxb hxc
      da dx db dc hn he hQ hother hfull hcap h.2 h.1
  · exact exposed_host_pair_impossible density hc hS b x a c hxb.symm hab.symm hbc hac hax.symm hxc
      db dx da dc hn he hQ (fun v h1 h2 h3 h4 => hother v h2 h1 h3 h4) hfull hcap h.2 h.1
  · exact exposed_host_pair_impossible density hc hS c x a b hxc.symm hac.symm hbc.symm hab hax.symm hxb
      dc dx da db hn he hQ (fun v h1 h2 h3 h4 => hother v h2 h3 h1 h4) hfull hcap h.2 h.1

end Main7A2.Lean0R155
#print axioms Main7A2.Lean0R155.zero_six_residual_of_column_cap
