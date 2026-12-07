import Main7A2.CollabDoubleTriangleLocks
import Main7A2.AuditR113GlobalRouting
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
open ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z u v : V}

/-- Normalize the unique missing colour of the full root to be
missing at the remote vertex too. This changes neither root star
nor any common-present colour anywhere in the graph. -/
theorem collab_triangle_normalize (hc : SevenCritical G)
    (e : G.Adj x y) (dx : G.degree x = 7) (dy : G.degree y = 4)
    (hyz : y ≠ z) (hyu : y ≠ u) (hyv : y ≠ v) (dz : G.degree z ≤ 4) (huv : u ≠ v)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj x z)
    (g : (FanRoot G x y).Adj x u) (j : (FanRoot G x y).Adj u z)
    (g' : (FanRoot G x y).Adj x v) (j' : (FanRoot G x y).Adj v z)
    {a : Fin 7} (ha : φ.Missing x a) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      GlobalStable φ ψ (univ \ commonPresent φ) ∧
      ψ.Missing z a ∧ commonPresent ψ = commonPresent φ := by
  classical
  by_cases haz : φ.Missing z a
  · exact ⟨φ,global_stable_refl φ _,haz,rfl⟩
  have hzcard := remote_missing_card e f.ne.symm hyz.symm φ
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ z).card by omega)
  have hbz := (mem_filter.mp hb).2
  have hxcard := φ.degree_add_fanMissing e x
  simp only [dx,true_or,ite_true] at hxcard
  have hxa : φ.retainedMissing univ x = {a} := by
    symm
    apply eq_of_subset_of_card_le
    · intro c h
      have he := mem_singleton.mp h
      exact mem_filter.mpr ⟨mem_univ _,he.symm ▸ ha⟩
    · rw [card_singleton]; omega
  have hbx : ¬ φ.Missing x b := by
    intro h
    have hmem : b ∈ φ.retainedMissing univ x := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [hxa] at hmem
    exact haz (mem_singleton.mp hmem ▸ hbz)
  have hby : φ.Missing y b := by
    by_contra hn
    exact r49c_double_triangle_present hc e dx dy hyz hyu hyv dz huv φ f g j g' j'
      b (mem_filter.mpr ⟨mem_univ _,hbx,hn⟩) hbz
  obtain ⟨ψ,hs,haz',_⟩ := global_cross hc e φ f.ne.symm hyz.symm
    (A := univ \ commonPresent φ)
    (mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_filter.mp h).2.1 ha⟩)
    (mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_filter.mp h).2.2 hby⟩)
    (.inl ⟨ha,hby⟩) hbz
  refine ⟨ψ,hs,haz',?_⟩
  ext c
  simp only [commonPresent,mem_filter,mem_univ,true_and,hs.1,hs.2.1]

/-- In the normalized table the two noncommon triangle edges both
use colours missing at the quartic root, not the full root. -/
theorem collab_triangle_noncommon_legs (hc : SevenCritical G)
    (e : G.Adj x y) (dx : G.degree x = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (g : (FanRoot G x y).Adj x v) (j : (FanRoot G x y).Adj u z)
    {a : Fin 7} (ha : φ.Missing x a) (haz : φ.Missing z a)
    (hg : φ.colour g ∉ commonPresent φ) (hj : φ.colour j ∉ commonPresent φ) :
    φ.Missing y (φ.colour g) ∧ φ.Missing y (φ.colour j) := by
  classical
  have hxcard := φ.degree_add_fanMissing e x
  simp only [dx,true_or,ite_true] at hxcard
  have hxa : φ.retainedMissing univ x = {a} := by
    symm
    apply eq_of_subset_of_card_le
    · intro c h
      have he := mem_singleton.mp h
      exact mem_filter.mpr ⟨mem_univ _,he.symm ▸ ha⟩
    · rw [card_singleton]; omega
  have hx (c : Fin 7) (h : φ.Missing x c) : c = a := by
    have hmem : c ∈ φ.retainedMissing univ x := mem_filter.mpr ⟨mem_univ _,h⟩
    rwa [hxa,mem_singleton] at hmem
  constructor
  · by_contra h
    exact hg (mem_filter.mpr ⟨mem_univ _,fun hm => hm g rfl,h⟩)
  · by_contra h
    apply hj
    refine mem_filter.mpr ⟨mem_univ _,?_,h⟩
    intro hm
    exact haz j.symm ((φ.symmetric j.symm).trans (hx _ hm))

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.collab_triangle_normalize
#print axioms Main7A2.AuditSpecial.collab_triangle_noncommon_legs
