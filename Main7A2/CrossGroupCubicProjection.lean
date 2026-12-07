import Main7A2.AuditGeneralNearTight
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.CrossGroupCubic
open AuditGeneralPalette
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- Generic first projection in LMZ Lemma 2.3. The retained
full-root star forces its other endpoints to have degree >= k-1. -/
theorem root_low_stem (hG : ¬ HasKColouring G k)
    {x y z : V} (e : G.Adj x y) (hx : G.degree x=k)
    (hy : G.degree y=3) (hk0 : 4≤k) (hz : G.degree z+2≤k) (hyz : y≠z)
    (φ : ProperEdgeColouring (FanRoot G x y) k)
    {c : Fin k} (hc : c∈commonPresent φ)
    (g : (FanRoot G x y).Adj x z) : φ.colour g=c := by
  classical
  have hcard := commonPresent_card hG e φ
  have hC : commonPresent φ={c} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hc)
    simp
    omega
  by_contra hn
  let K := univ \ commonPresent φ
  let H := φ.rootedRetention K
  have hk : K.card+1=k := by
    dsimp [K]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hC,card_singleton]
    have hp := card_le_univ (commonPresent φ)
    rw [hC,card_singleton,Fintype.card_fin] at hp
    omega
  have hret : H.Adj x z := .inl ⟨g,mem_sdiff.mpr ⟨mem_univ _,by simpa [hC] using hn⟩⟩
  obtain ⟨F,hFH,hF,hroot,hsum,ex,ey,hcap,sy,fy⟩ :=
    common_palette_tight_kernel hG e φ (by omega) (by omega)
  have hf := AuditTight.star_of_degree_eq hFH ex hret
  have hfull := AuditTight.tight_other_full hF
    (fun v => (SimpleGraph.degree_le_of_le hFH).trans (hcap v)) hroot hsum hf hyz.symm
  have hle := SimpleGraph.degree_le_of_le (hFH.trans (retained_le e φ K)) (v:=z)
  change F.degree z = K.card at hfull
  omega

/-- Generic second projection: a low end of a retained cubic arm
can only use the unique common colour. Applies to k=6 and k=7. -/
theorem retained_low_leg (hG : ¬ HasKColouring G k)
    {x y w z : V} (e : G.Adj x y) (hx : G.degree x=k)
    (hy : G.degree y=3) (hk : 4≤k) (hz : G.degree z+2≤k)
    (hxw : x≠w) (hxz : x≠z) (hyz : y≠z)
    (φ : ProperEdgeColouring (FanRoot G x y) k)
    {c : Fin k} (hc : c∈commonPresent φ)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f≠c) : φ.colour g=c :=
  near_tight_low_arm hG e (by omega) (by omega) (by omega) hz
    hxw hxz hyz φ c (mem_filter.mp hc).2.1 (mem_filter.mp hc).2.2 f g hf

end Main7A2.CrossGroupCubic
#print axioms Main7A2.CrossGroupCubic.root_low_stem
#print axioms Main7A2.CrossGroupCubic.retained_low_leg
