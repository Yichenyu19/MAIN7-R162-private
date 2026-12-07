import Main7A2.CrossGroupCubicLinks
import Main7A2.Lean2EqualityQuarticOpsLight
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.Lean1CubicPrivacy
open AuditGeneralPalette Main7A2.CrossGroupCubic
open Main7A2.Lean2Equality.Physical (r46c_generic_exterior_swap)
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℕ}

structure CubicOwnerPair (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (x y w z t : V) where
  hk : 4 ≤ K
  edge : G.Adj x y
  dx : G.degree x = K
  dy : G.degree y = 3
  dw : G.degree w = K
  dz : G.degree z + 2 ≤ K
  dt : G.degree t + 2 ≤ K
  hxw : x ≠ w
  hyz : y ≠ z
  hyt : y ≠ t
  g : (FanRoot G x y).Adj x z
  f : (FanRoot G x y).Adj y w
  d : (FanRoot G x y).Adj w t

namespace CubicOwnerPair
variable {x y w z t : V} (R : CubicOwnerPair G K x y w z t)
include R

theorem common_eq (hc : ¬ HasKColouring G K) (φ : ProperEdgeColouring (FanRoot G x y) K)
    {c : Fin K} (hcR : c ∈ commonPresent φ) : commonPresent φ = {c} := by
  have h := commonPresent_card hc R.edge φ
  rw [R.dx,R.dy] at h
  symm
  apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hcR)
  simp
  omega

theorem full_missing_eq (φ : ProperEdgeColouring (FanRoot G x y) K)
    {m : Fin K} (hm : φ.Missing x m) : φ.retainedMissing univ x = {m} := by
  classical
  have h := φ.degree_add_fanMissing R.edge x
  simp only [R.dx,true_or,ite_true] at h
  have hs : {m} ⊆ φ.retainedMissing univ x := singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,hm⟩)
  symm
  apply eq_of_subset_of_card_le hs
  simp
  omega

theorem retained_stem_missing (hc : ¬ HasKColouring G K)
    (φ : ProperEdgeColouring (FanRoot G x y) K)
    {c : Fin K} (hcR : c ∈ commonPresent φ) (hf : φ.colour R.f ≠ c) :
    φ.Missing x (φ.colour R.f) := by
  by_contra hn
  have h : φ.colour R.f ∈ commonPresent φ := mem_filter.mpr
    ⟨mem_univ _,hn,fun h => h R.f rfl⟩
  rw [R.common_eq hc φ hcR] at h
  exact hf (mem_singleton.mp h)

theorem root_leg (hc : ¬ HasKColouring G K)
    (φ : ProperEdgeColouring (FanRoot G x y) K)
    {c : Fin K} (hcR : c ∈ commonPresent φ) : φ.colour R.g = c :=
  root_low_stem hc R.edge R.dx R.dy R.hk R.dz R.hyz φ hcR R.g

theorem retained_leg (hc : ¬ HasKColouring G K)
    (φ : ProperEdgeColouring (FanRoot G x y) K)
    {c : Fin K} (hcR : c ∈ commonPresent φ) (hf : φ.colour R.f ≠ c) :
    φ.colour R.d = c := by
  have hxt : x ≠ t := by intro h; have ht := R.dt; rw [← h,R.dx] at ht; omega
  exact retained_low_leg hc R.edge R.dx R.dy R.hk R.dt R.hxw hxt R.hyt φ hcR R.f R.d hf

theorem low_distinct (hc : ¬ HasKColouring G K) (φ : ProperEdgeColouring (FanRoot G x y) K)
    {c : Fin K} (hcR : c ∈ commonPresent φ) (hf : φ.colour R.f ≠ c) : z ≠ t := by
  intro h
  subst t
  exact φ.proper R.g.symm R.d.symm R.hxw
    ((φ.symmetric R.g.symm).trans ((R.root_leg hc φ hcR).trans
      ((R.retained_leg hc φ hcR hf).symm.trans (φ.symmetric R.d.symm).symm)))

theorem no_shared_cubic_missing (hc : ¬ HasKColouring G K)
    (φ : ProperEdgeColouring (FanRoot G x y) K) {c p : Fin K}
    (hcR : c ∈ commonPresent φ) (hp : φ.Missing y p) (hf : φ.colour R.f ≠ c)
    (hz : φ.Missing z p) (ht : φ.Missing t p) : False := by
  have hxt : x ≠ t := by intro h; have ht := R.dt; rw [← h,R.dx] at ht; omega
  exact CrossGroupCubic.no_shared_cubic_missing hc R.edge R.dx R.dy R.hk R.dz R.dt R.hxw hxt R.hyz R.hyt
    (R.low_distinct hc φ hcR hf) φ hcR hp R.g R.f R.d hf hz ht

/-- Normalize the actual root low end to miss the unique full-root
vacancy, without changing the cubic star or the common palette. -/
theorem normalize_root_low (hc : ¬ HasKColouring G K)
    (φ : ProperEdgeColouring (FanRoot G x y) K) {c m : Fin K}
    (hcR : c ∈ commonPresent φ) (hm : φ.Missing x m) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) K,
      c ∈ commonPresent ψ ∧ ψ.Missing x m ∧ ψ.Missing z m ∧
      ψ.colour R.f = φ.colour R.f := by
  classical
  by_cases h : φ.Missing z m
  · exact ⟨φ,hcR,hm,h,rfl⟩
  have hzx : z ≠ x := R.g.ne.symm
  have hz := φ.degree_add_fanMissing R.edge z
  simp only [hzx,R.hyz.symm,or_self,ite_false,Nat.add_zero] at hz
  have hdz := R.dz
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ z).card by omega)
  have hpz := (mem_filter.mp hp).2
  have hpc : p ≠ c := fun he => hpz R.g.symm ((φ.symmetric R.g.symm).trans ((R.root_leg hc φ hcR).trans he.symm))
  have hpx : ¬ φ.Missing x p := by
    intro hm'
    have hmem : p ∈ φ.retainedMissing univ x := mem_filter.mpr ⟨mem_univ _,hm'⟩
    rw [R.full_missing_eq φ hm] at hmem
    exact h (mem_singleton.mp hmem ▸ hpz)
  have hpy : φ.Missing y p := by
    by_contra hn
    have hpR : p ∈ commonPresent φ := mem_filter.mpr ⟨mem_univ _,hpx,hn⟩
    rw [R.common_eq hc φ hcR] at hpR
    exact hpc (mem_singleton.mp hpR)
  obtain ⟨ψ,hx,hy,hkeep,_,_,hmz,_⟩ := r46c_generic_exterior_swap hc R.edge hzx R.hyz.symm
    φ hm hpy (.inr hpz)
  exact ⟨ψ,mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hcR).2.1 ((hx c).1 h),
    fun h => (mem_filter.mp hcR).2.2 ((hy c).1 h)⟩,(hx m).2 hm,hmz.2 hpz,hkeep R.f⟩

/-- Any missing colour at a low leg other than the unique full-root
vacancy and common colour is a cubic vacancy. -/
theorem low_missing_cubic (hc : ¬ HasKColouring G K) (φ : ProperEdgeColouring (FanRoot G x y) K)
    {c m p : Fin K} (hcR : c ∈ commonPresent φ) (hm : φ.Missing x m)
    (hpc : p ≠ c) (hpm : p ≠ m) : φ.Missing y p := by
  by_contra hp
  have hpx : ¬ φ.Missing x p := by
    intro h
    have hmem : p ∈ φ.retainedMissing univ x := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [R.full_missing_eq φ hm] at hmem
    exact hpm (mem_singleton.mp hmem)
  have hpR : p ∈ commonPresent φ := mem_filter.mpr ⟨mem_univ _,hpx,hp⟩
  rw [R.common_eq hc φ hcR] at hpR
  exact hpc (mem_singleton.mp hpR)

end CubicOwnerPair
end Main7A2.Lean1CubicPrivacy
#print axioms Main7A2.Lean1CubicPrivacy.CubicOwnerPair.common_eq
#print axioms Main7A2.Lean1CubicPrivacy.CubicOwnerPair.full_missing_eq
#print axioms Main7A2.Lean1CubicPrivacy.CubicOwnerPair.retained_stem_missing
#print axioms Main7A2.Lean1CubicPrivacy.CubicOwnerPair.root_leg
#print axioms Main7A2.Lean1CubicPrivacy.CubicOwnerPair.retained_leg
#print axioms Main7A2.Lean1CubicPrivacy.CubicOwnerPair.low_distinct
#print axioms Main7A2.Lean1CubicPrivacy.CubicOwnerPair.no_shared_cubic_missing
#print axioms Main7A2.Lean1CubicPrivacy.CubicOwnerPair.normalize_root_low
#print axioms Main7A2.Lean1CubicPrivacy.CubicOwnerPair.low_missing_cubic
