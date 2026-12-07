import Main7A2.R48CHExteriorSwap
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2400000
namespace Main7A2.AuditSpecial.FourSixRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {x y : V} (R : FourSixRoot G x y)
include R

theorem r48c_H_no_two_present (hc : SevenCritical G)
    {a b z u : V} (ha : G.degree a = 6) (hb : G.degree b = 6)
    (hax : a ≠ x) (hbx : b ≠ x) (hay : a ≠ y) (hby : b ≠ y)
    (hab : a ≠ b) (hyz : y ≠ z) (hyu : y ≠ u) (hzu : z ≠ u)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c : Fin 7}
    (hcR : c ∈ commonPresent φ)
    (f : (FanRoot G x y).Adj x z) (j : (FanRoot G x y).Adj x u)
    (ga : (FanRoot G x y).Adj z a) (gb : (FanRoot G x y).Adj z b)
    (da : (FanRoot G x y).Adj u a) (db : (FanRoot G x y).Adj u b)
    (hac : ¬ φ.Missing a c) (hbc : ¬ φ.Missing b c) : False := by
  have step {v : V} (hyv : y ≠ v)
      (e : (FanRoot G x y).Adj x v) (g : (FanRoot G x y).Adj v a)
      (d : (FanRoot G x y).Adj v b) (he : φ.colour e ≠ c) : False := by
    have hg : φ.colour g = c := by
      by_contra hn
      exact hac (R.r47c_six_twohop_missing hc hyv hax.symm hay.symm ha φ hcR e g he hn)
    have hd : φ.colour d = c := by
      by_contra hn
      exact hbc (R.r47c_six_twohop_missing hc hyv hbx.symm hby.symm hb φ hcR e d he hn)
    exact φ.proper g d hab (hg.trans hd.symm)
  by_cases hf : φ.colour f = c
  · exact step hyu j da db (fun hj => φ.proper f j hzu (hf.trans hj.symm))
  · exact step hyz f ga gb hf

end Main7A2.AuditSpecial.FourSixRoot
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

theorem r48c_H_two_leaves (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {v : V} (hv : G.degree v = 4) (hf : (fullNeighbours G v).card = 2) :
    ∃ s t : V, s ≠ t ∧ G.degree s = 6 ∧ G.degree t = 6 ∧ G.Adj v s ∧ G.Adj v t := by
  classical
  let S := G.neighborFinset v \ fullNeighbours G v
  have hsub : fullNeighbours G v ⊆ G.neighborFinset v :=
    fun w hw => (G.mem_neighborFinset v w).2 ((mem_fullNeighbours G v w).1 hw).1
  have hcard : S.card = 2 := by
    dsimp [S]
    rw [card_sdiff_of_subset hsub,SimpleGraph.card_neighborFinset_eq_degree,hv,hf]
  have h6 (w : V) (hw : w ∈ S) : G.degree w = 6 := by
    obtain ⟨hN,hF⟩ := mem_sdiff.mp hw
    have e := (G.mem_neighborFinset v w).1 hN
    have hsum := critical_adj_degree_sum G hc e
    have hmax := hc.max_degree_le w
    have hn5 : G.degree w ≠ 5 := fun h => r44c_no_tight45 G hc hS hv h e
    have hn7 : G.degree w ≠ 7 := fun h => hF ((mem_fullNeighbours G v w).2 ⟨e,h⟩)
    omega
  obtain ⟨s,t,hst,he⟩ := card_eq_two.mp hcard
  have hs : s ∈ S := by rw [he]; simp
  have ht : t ∈ S := by rw [he]; simp
  exact ⟨s,t,hst,h6 s hs,h6 t ht,(G.mem_neighborFinset v s).1 (mem_sdiff.mp hs).1,
    (G.mem_neighborFinset v t).1 (mem_sdiff.mp ht).1⟩

end Main7A2
#print axioms Main7A2.AuditSpecial.FourSixRoot.r48c_H_no_two_present
#print axioms Main7A2.r48c_H_two_leaves
