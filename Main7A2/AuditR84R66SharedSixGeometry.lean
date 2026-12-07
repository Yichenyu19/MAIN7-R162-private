import Main7A2.AuditR84R66ThreeEdgeBoundary
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
open PaletteBoundary
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Exact elementary boundary of the genuine shared-six fan. -/
structure SharedSixBoundary (G : SimpleGraph V) [DecidableRel G.Adj] (s x y : V) where
  ex : G.Adj s x
  hs : G.degree s = 6
  hx : G.degree x = 5
  hy : G.degree y = 5
  hys : y ≠ s
  hyx : y ≠ x
  cover : ElementaryCover (FanRoot G s x) ({s,x,y}:Finset V)

namespace SharedSixBoundary
variable {s x y : V} (R : SharedSixBoundary G s x y)

def core (_R : SharedSixBoundary G s x y) : Finset V := {s,x,y}

def outer (R : SharedSixBoundary G s x y) : Finset V :=
  univ.filter (fun v => v ∉ R.core ∧ ∃ t ∈ R.core, G.Adj t v)

theorem core_card : R.core.card = 3 := by
  simp [core,R.ex.ne,R.hys.symm,R.hyx.symm]

theorem root_missing_card (φ : ProperEdgeColouring (FanRoot G s x) 7)
    {t : V} (ht : t ∈ R.core) :
    2 ≤ (φ.retainedMissing univ t).card := by
  have h := φ.degree_add_fanMissing R.ex t
  simp only [core,mem_insert,mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · simp [R.hs] at h
    omega
  · simp [R.hx] at h
    omega
  · simp [R.hy,R.hys,R.hyx] at h
    omega

theorem outside_roots {v : V} (hv : v ∉ R.core) : v ≠ s ∧ v ≠ x := by
  constructor <;> intro he <;> exact hv (by simp [core,he])

theorem outside_degree (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G s x) 7) {v : V} (hv : v ∉ R.core)
    (hn : ∀ c, ¬ φ.Missing v c) : G.degree v = 7 := by
  classical
  have hroot := R.outside_roots hv
  have h := remote_missing_card R.ex hroot.1 hroot.2 φ
  have he : φ.retainedMissing univ v = ∅ := by
    ext c
    simp only [notMem_empty,iff_false]
    intro hm
    exact hn c (mem_filter.mp hm).2
  rw [he,card_empty] at h
  have hmax := hc.max_degree_le v
  omega

theorem one_edge_full (hc : SevenCritical G)
    {t v : V} (ht : t ∈ R.core) (hv : v ∉ R.core) (e : G.Adj t v) :
    G.degree v = 7 := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour R.ex
  let A := (univ : Finset (Fin 7)) \ φ.retainedMissing univ t
  let T : BoundaryTable (FanRoot G s x) R.core t A :=
    ⟨φ,by intro c; simp [A,retainedMissing]⟩
  have hroot := R.outside_roots hv
  have l : (FanRoot G s x).Adj t v := (fanRoot_adj_of_ne e.symm hroot.1 hroot.2).symm
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ t).card by
    have h := R.root_missing_card φ ht
    omega)
  exact R.outside_degree hc φ hv (adjacent_no_missing T R.cover ht hv l b (by simp [A,hb]))

theorem two_edge_full (hc : SevenCritical G)
    {t v w : V} (ht : t ∈ R.core) (hv : v ∉ R.core) (hw : w ∉ R.core)
    (e : G.Adj t v) (f : G.Adj v w) : G.degree w = 7 := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour R.ex
  let A := (univ : Finset (Fin 7)) \ φ.retainedMissing univ t
  let T : BoundaryTable (FanRoot G s x) R.core t A :=
    ⟨φ,by intro c; simp [A,retainedMissing]⟩
  have hroot := R.outside_roots hv
  have l : (FanRoot G s x).Adj t v := (fanRoot_adj_of_ne e.symm hroot.1 hroot.2).symm
  have j : (FanRoot G s x).Adj w v := (fanRoot_adj_of_ne f hroot.1 hroot.2).symm
  have hcard := R.root_missing_card φ ht
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ t).card by omega)
  obtain ⟨c,hc',hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b}:Finset (Fin 7)).card < (φ.retainedMissing univ t).card by simp; omega)
  exact R.outside_degree hc φ hw (tight_path_no_missing T R.cover ht hw l j
    (b₁ := b) (b₂ := c) (by simp [A,hb]) (by simp [A,hc'])
    (fun he => hn (by simp [he])))

theorem three_edge_ge_six (hc : SevenCritical G)
    {v w z : V} (hv : v ∉ R.core) (hw : w ∉ R.core) (hz : z ∉ R.core)
    (e : G.Adj x v) (f : G.Adj v w) (g : G.Adj w z) :
    6 ≤ G.degree z := by
  classical
  by_contra hn
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour R.ex
  let A := (univ : Finset (Fin 7)) \ φ.retainedMissing univ x
  let T : BoundaryTable (FanRoot G s x) R.core x A :=
    ⟨φ,by intro c; simp [A,retainedMissing]⟩
  have hcount := φ.degree_add_fanMissing R.ex x
  simp only [R.hx,or_true,ite_true] at hcount
  have hA : A.card = 4 := by
    dsimp [A]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have hvR := R.outside_roots hv
  have hwR := R.outside_roots hw
  have hzR := R.outside_roots hz
  have l₁ : (FanRoot G s x).Adj x v := (fanRoot_adj_of_ne e.symm hvR.1 hvR.2).symm
  have l₂ : (FanRoot G s x).Adj v w := fanRoot_adj_of_ne f hvR.1 hvR.2
  have l₃ : (FanRoot G s x).Adj z w := (fanRoot_adj_of_ne g hwR.1 hwR.2).symm
  have hVac := remote_missing_card R.ex hzR.1 hzR.2 φ
  exact three_edge_no_two_missing T R.cover (by simp [core]) hz hA l₁ l₂ l₃ (by change 2 ≤ (φ.retainedMissing univ z).card; omega)

end SharedSixBoundary
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.SharedSixBoundary.one_edge_full
#print axioms Main7A2.AuditSpecial.SharedSixBoundary.two_edge_full
#print axioms Main7A2.AuditSpecial.SharedSixBoundary.three_edge_ge_six
