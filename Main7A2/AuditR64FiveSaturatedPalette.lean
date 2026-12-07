import Main7A2.AuditR64SinglePThree
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The real saturated full star at a five-vertex. -/
structure FiveSaturation (G : SimpleGraph V) [DecidableRel G.Adj] (w y a b d : V) where
  edge : G.Adj w y
  dw : G.degree w = 7
  dy : G.degree y = 5
  da : G.degree a ≤ 5
  db : G.degree b ≤ 5
  dd : G.degree d ≤ 5
  ab : a ≠ b
  ad : a ≠ d
  bd : b ≠ d
  legA : (FanRoot G w y).Adj w a
  legB : (FanRoot G w y).Adj w b
  legD : (FanRoot G w y).Adj w d

namespace FiveSaturation
variable {w y a b d : V} (R : FiveSaturation G w y a b d)
include R

def rotate : FiveSaturation G w y b d a :=
  ⟨R.edge,R.dw,R.dy,R.db,R.dd,R.da,R.bd,R.ab.symm,R.ad.symm,R.legB,R.legD,R.legA⟩

def flip : FiveSaturation G w y a d b :=
  ⟨R.edge,R.dw,R.dy,R.da,R.dd,R.db,R.ad,R.ab,R.bd.symm,R.legA,R.legD,R.legB⟩

theorem root_missing (φ : ProperEdgeColouring (FanRoot G w y) 7) :
    ∃ β : Fin 7, φ.retainedMissing univ w = {β} := by
  classical
  have h := φ.degree_add_fanMissing R.edge w
  simp only [R.dw,true_or,ite_true] at h
  exact card_eq_one.mp (by omega : (φ.retainedMissing univ w).card = 1)

theorem root_missing_eq (φ : ProperEdgeColouring (FanRoot G w y) 7)
    {β : Fin 7} (hβ : φ.Missing w β) : φ.retainedMissing univ w = {β} := by
  classical
  obtain ⟨c,hc⟩ := R.root_missing φ
  have h : β ∈ φ.retainedMissing univ w := mem_filter.mpr ⟨mem_univ _,hβ⟩
  rw [hc,mem_singleton] at h
  rw [hc,h]

theorem legA_common (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G w y) 7) :
    φ.colour R.legA ∈ commonPresent φ := by
  classical
  by_contra hn
  have hay := (fanRoot_spoke_iff.mp R.legA).2
  have hby := (fanRoot_spoke_iff.mp R.legB).2
  have hdy := (fanRoot_spoke_iff.mp R.legD).2
  have hyA : φ.Missing y (φ.colour R.legA) := by
    by_contra h
    exact hn (mem_filter.mpr ⟨mem_univ _,fun h' => h' R.legA rfl,h⟩)
  obtain ⟨β,hβ⟩ := R.root_missing φ
  have hwb : φ.Missing w β := by
    have h : β ∈ φ.retainedMissing univ w := by rw [hβ]; simp
    exact (mem_filter.mp h).2
  have hfan : φ.IsVizingFan ({y,a} : Finset V) := by
    have h : φ.IsVizingFan (insert a ({y} : Finset V)) :=
      .insert .root (by simp) (by simp [hay]) R.legA hyA
    have he : insert a ({y} : Finset V) = {y,a} := by ext v; simp [or_comm]
    exact he ▸ h
  let A := φ.retainedMissing univ y
  let B := φ.retainedMissing univ a
  let C := φ.retainedMissing univ w
  have hA := φ.degree_add_fanMissing R.edge y
  simp only [R.dy,or_true,ite_true] at hA
  have hB := φ.degree_add_fanMissing R.edge a
  simp only [R.legA.ne.symm,hay,or_self,ite_false,Nat.add_zero] at hB
  have hC := φ.degree_add_fanMissing R.edge w
  simp only [R.dw,true_or,ite_true] at hC
  have hAB : Disjoint A B := by
    apply disjoint_left.mpr
    intro c ha hb
    exact hfan.missing_disjoint R.edge hc.no_seven_colour hwb
      (by simp : y ∈ ({y,a} : Finset V)) (by simp : a ∈ ({y,a} : Finset V))
      hay.symm (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hABC : Disjoint (A ∪ B) C := by
    apply disjoint_left.mpr
    intro c h hc'
    rcases mem_union.mp h with h | h
    · exact hfan.no_common_missing_with_centre R.edge hc.no_seven_colour
        (by simp : y ∈ ({y,a} : Finset V)) (mem_filter.mp hc').2 (mem_filter.mp h).2
    · exact hfan.no_common_missing_with_centre R.edge hc.no_seven_colour
        (by simp : a ∈ ({y,a} : Finset V)) (mem_filter.mp hc').2 (mem_filter.mp h).2
  have hU : 6 ≤ ((A ∪ B) ∪ C).card := by
    rw [card_union_of_disjoint hABC,card_union_of_disjoint hAB]
    change 5 + A.card = 8 at hA
    change G.degree a + B.card = 7 at hB
    change 7 + C.card = 8 at hC
    have ha := R.da
    omega
  have hchoose : φ.colour R.legB ∈ (A ∪ B) ∪ C ∨
      φ.colour R.legD ∈ (A ∪ B) ∪ C := by
    by_contra h
    push Not at h
    have hsub : ({φ.colour R.legB,φ.colour R.legD} : Finset (Fin 7)) ⊆
        univ \ ((A ∪ B) ∪ C) := by
      intro c hc'
      simp only [mem_insert,mem_singleton] at hc'
      rcases hc' with rfl | rfl
      · exact mem_sdiff.mpr ⟨mem_univ _,h.1⟩
      · exact mem_sdiff.mpr ⟨mem_univ _,h.2⟩
    have hh := card_le_card hsub
    rw [card_pair (φ.proper R.legB R.legD R.bd),card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin] at hh
    omega
  have impossible {v : V} (f : (FanRoot G w y).Adj w v)
      (hvy : v ≠ y) (hva : v ≠ a) (hv : G.degree v ≤ 5)
      (hf : φ.colour f ∈ (A ∪ B) ∪ C) : False := by
    have hm := (mem_union.mp hf).resolve_right (fun h => (mem_filter.mp h).2 f rfl)
    have hvn : v ∉ ({y,a} : Finset V) := by simp [hvy,hva]
    have hfan' : φ.IsVizingFan (insert v ({y,a} : Finset V)) := by
      rcases mem_union.mp hm with h | h
      · exact .insert hfan (by simp : y ∈ ({y,a} : Finset V)) hvn f (mem_filter.mp h).2
      · exact .insert hfan (by simp : a ∈ ({y,a} : Finset V)) hvn f (mem_filter.mp h).2
    let D := φ.retainedMissing univ v
    have hD := φ.degree_add_fanMissing R.edge v
    simp only [f.ne.symm,hvy,or_self,ite_false,Nat.add_zero] at hD
    have hd : Disjoint ((A ∪ B) ∪ C) D := by
      apply disjoint_left.mpr
      intro c hc' hd'
      rcases mem_union.mp hc' with h | h
      · rcases mem_union.mp h with h | h
        · exact hfan'.missing_disjoint R.edge hc.no_seven_colour hwb
            (by simp : y ∈ insert v ({y,a} : Finset V))
            (by simp : v ∈ insert v ({y,a} : Finset V)) hvy.symm (mem_filter.mp h).2 (mem_filter.mp hd').2
        · exact hfan'.missing_disjoint R.edge hc.no_seven_colour hwb
            (by simp : a ∈ insert v ({y,a} : Finset V))
            (by simp : v ∈ insert v ({y,a} : Finset V)) hva.symm (mem_filter.mp h).2 (mem_filter.mp hd').2
      · exact hfan'.no_common_missing_with_centre R.edge hc.no_seven_colour
          (by simp : v ∈ insert v ({y,a} : Finset V)) (mem_filter.mp h).2 (mem_filter.mp hd').2
    have h := card_le_card (subset_univ (((A ∪ B) ∪ C) ∪ D))
    rw [card_union_of_disjoint hd,card_univ,Fintype.card_fin] at h
    change G.degree v + D.card = 7 at hD
    omega
  rcases hchoose with h | h
  · exact impossible R.legB hby R.ab.symm R.db h
  · exact impossible R.legD hdy R.ad.symm R.dd h

theorem common_triple (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G w y) 7) :
    commonPresent φ = {φ.colour R.legA,φ.colour R.legB,φ.colour R.legD} := by
  classical
  have hR := commonPresent_card hc R.edge φ
  rw [R.dw,R.dy] at hR
  symm
  apply eq_of_subset_of_card_le
  · intro c h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact R.legA_common hc φ
    · exact R.rotate.legA_common hc φ
    · exact R.rotate.rotate.legA_common hc φ
  · have h : ({φ.colour R.legA,φ.colour R.legB,φ.colour R.legD} : Finset (Fin 7)).card = 3 := by
      simp [φ.proper R.legA R.legB R.ab,φ.proper R.legA R.legD R.ad,φ.proper R.legB R.legD R.bd]
    omega

theorem colour_cases (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G w y) 7)
    {β : Fin 7} (hβ : φ.Missing w β) (c : Fin 7) :
    c = β ∨ c ∈ commonPresent φ ∨ φ.Missing y c := by
  classical
  by_cases hw : φ.Missing w c
  · have h : c ∈ φ.retainedMissing univ w := mem_filter.mpr ⟨mem_univ _,hw⟩
    rw [R.root_missing_eq φ hβ,mem_singleton] at h
    exact .inl h
  by_cases hy : φ.Missing y c
  · exact .inr (.inr hy)
  exact .inr (.inl (mem_filter.mpr ⟨mem_univ _,hw,hy⟩))

theorem common_root_link (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G w y) 7)
    {m c : Fin 7} (hm : φ.Missing y m) (hcR : c ∈ commonPresent φ) :
    (φ.twoColour m c).Reachable y w := by
  classical
  by_contra hsep
  let ψ := φ.kempeSwap m c y
  have hcy : ψ.Missing y c :=
    (φ.missing_kempeSwap m c c y y SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hm)
  have conflict {v : V} (f : (FanRoot G w y).Adj w v)
      (hf : φ.colour f = c) (hc' : ψ.colour f ∈ commonPresent ψ) : False := by
    have hcol := φ.kempeSwap_colour_of_not_reachable m c f hsep
    exact (mem_filter.mp hc').2.2 ((hcol.trans hf).symm ▸ hcy)
  rw [R.common_triple hc φ] at hcR
  simp only [mem_insert,mem_singleton] at hcR
  rcases hcR with h | h | h
  · exact conflict R.legA h.symm (R.legA_common hc ψ)
  · exact conflict R.legB h.symm (R.rotate.legA_common hc ψ)
  · exact conflict R.legD h.symm (R.rotate.rotate.legA_common hc ψ)

end FiveSaturation
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.FiveSaturation.root_missing
#print axioms Main7A2.AuditSpecial.FiveSaturation.root_missing_eq
#print axioms Main7A2.AuditSpecial.FiveSaturation.legA_common
#print axioms Main7A2.AuditSpecial.FiveSaturation.common_triple
#print axioms Main7A2.AuditSpecial.FiveSaturation.colour_cases
#print axioms Main7A2.AuditSpecial.FiveSaturation.common_root_link
