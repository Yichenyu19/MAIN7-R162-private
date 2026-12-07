import Main7A2.AuditBetaTightPath
import Main7A2.AuditTightProjection

open Finset
open Main7 Main7.ProperEdgeColouring

noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

namespace Main7A2.AuditBetaPath

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- The exact BetaTable palette is forced by the actual tight degrees,
not an added colouring-orbit assumption. -/
theorem exists_betaTable_of_tight (hG : ¬ HasKColouring G k)
    {x y : V} (hxy : G.Adj x y) (hx : G.degree x = 2) (hy : G.degree y = k)
    (φ : ProperEdgeColouring (FanRoot G x y) k) :
    ∃ β : Fin k, ∃ T : BetaTable G x y β, T.col = φ := by
  classical
  let A := φ.retainedMissing univ x
  let B := φ.retainedMissing univ y
  have ha := φ.degree_add_fanMissing hxy x
  have hb := φ.degree_add_fanMissing hxy y
  simp only [hx,true_or,ite_true] at ha
  simp only [hy,or_true,ite_true] at hb
  change 2 + A.card = k + 1 at ha
  change k + B.card = k + 1 at hb
  have hB : B.card = 1 := by omega
  obtain ⟨β,hβ⟩ := Finset.card_eq_one.mp hB
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro a hxa hya
    exact hG ⟨φ.restoreEdge a (by simpa [A,retainedMissing] using hxa)
      (by simpa [B,retainedMissing] using hya)⟩
  have hcard : (A ∪ B).card = k := by
    rw [Finset.card_union_of_disjoint hdis]
    omega
  have huniv : A ∪ B = univ := by
    apply Finset.eq_of_subset_of_card_le (subset_univ _)
    rw [hcard, card_univ, Fintype.card_fin]
  have hmy (a : Fin k) : φ.Missing y a ↔ a = β := by
    have hmem : a ∈ B ↔ φ.Missing y a := by simp [B,retainedMissing]
    rw [← hmem,hβ]
    simp
  have hmx (a : Fin k) : φ.Missing x a ↔ a ≠ β := by
    have hmem : a ∈ A ↔ φ.Missing x a := by simp [A,retainedMissing]
    rw [← hmem]
    constructor
    · intro h he
      exact Finset.disjoint_left.mp hdis h (by rw [hβ]; simp [he])
    · intro h
      have hu : a ∈ A ∪ B := by rw [huniv]; exact mem_univ a
      exact (mem_union.mp hu).resolve_right (by rw [hβ]; simpa only [mem_singleton] using h)
  exact ⟨β,⟨φ,hmx,hmy⟩,rfl⟩

/-- Physical tight-root path degree bound, with the palette constructed
from an actual root-deletion colouring. -/
theorem tight_path_degree (hc : EdgeMinimalObstruction G k)
    {x y w z : V} (hxy : G.Adj x y) (hx : G.degree x = 2) (hy : G.degree y = k)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (eyw : G.Adj y w) (ezw : G.Adj z w) :
    k ≤ G.degree z + 1 := by
  classical
  obtain ⟨φ⟩ := hc.colour_delete_edge hxy
  obtain ⟨β,T,heq⟩ := exists_betaTable_of_tight hc.uncolourable hxy hx hy φ
  have e : (FanRoot G x y).Adj y w := by
    have ee : (FanRoot G y x).Adj y w := fanRoot_spoke_iff.mpr ⟨eyw,hxw.symm⟩
    simpa only [FanRoot,Sym2.eq_swap (a := y) (b := x)] using ee
  have f : (FanRoot G x y).Adj z w := fanRoot_adj_of_ne ezw hxz.symm hyz.symm
  let M := φ.retainedMissing univ z
  have hM : M.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    by_contra hpq
    have hp' : T.col.Missing z p := by rw [heq]; simpa [M,retainedMissing] using hp
    have hq' : T.col.Missing z q := by rw [heq]; simpa [M,retainedMissing] using hq
    exact tight_path_no_two_missing T hc.uncolourable hxy.ne hxw hxz hyz e f hpq hp' hq'
  have hd := φ.degree_add_fanMissing hxy z
  simp only [hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hd
  change G.degree z + M.card = k at hd
  omega

end Main7A2.AuditBetaPath

namespace Main7A2.AuditTight

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In a physical 7-colour root table, a remote arm to a vertex of
degree at most four must be the shaved colour, if the stem survives.
This includes cubic arms without any extra low-vertex classification. -/
theorem remote_low_arm_colour (hc : SevenCritical G)
    {x y w z : V} (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hz : G.degree z ≤ 4) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y w) (he : φ.colour e ≠ γ)
    (f : (FanRoot G x y).Adj z w) :
    φ.colour f = γ := by
  classical
  by_contra hf
  let J := φ.colourMatching γ (G.deleteEdges_le _)
  let H := G.deleteEdges J.edgeSet
  have retained {a b : V} (ed : (FanRoot G x y).Adj a b) (hn : φ.colour ed ≠ γ) :
      H.Adj a b := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(SimpleGraph.deleteEdges_adj.mp ed).1,?_⟩
    intro hm
    obtain ⟨ed',hc'⟩ := SimpleGraph.Subgraph.mem_edgeSet.mp hm
    exact hn hc'
  have eyw := retained e he
  have ezw := retained f hf
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sx,sy,fx,fy⟩ :=
    cubic_full_shave hc hxy hx hy φ γ hpx hpy
  have hwF : F.degree w = 6 := fy w eyw hxw.symm
  have hwH : H.degree w = 6 := by
    have hle : F.degree w ≤ H.degree w := SimpleGraph.degree_le_of_le hFH
    have hu := hcap w
    change H.degree w ≤ 6 at hu
    omega
  have fF : F.Adj z w := (star_of_degree_eq hFH (hwF.trans hwH.symm) ezw.symm).symm
  have hpath := Main7A2.AuditBetaPath.tight_path_degree hF hroot hdx hdy
    hxw hxz hyz (sy w eyw) fF
  have hsub : F ≤ G := hFH.trans (G.deleteEdges_le _)
  have hdeg : F.degree z ≤ G.degree z := SimpleGraph.degree_le_of_le hsub
  omega

end Main7A2.AuditTight

#print axioms Main7A2.AuditBetaPath.exists_betaTable_of_tight
#print axioms Main7A2.AuditBetaPath.tight_path_degree
#print axioms Main7A2.AuditTight.remote_low_arm_colour
