import Main7A2.Lean1CubicNormalizeLight
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.Lean1CubicPrivacy
open AuditGeneralPalette Main7A2.CrossGroupCubic
open Main7A2.Lean2Equality.Physical (quartic_pair_ne r46c_generic_recolour r46c_generic_exterior_separation missing_swap_fixed_colour)
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℕ}

namespace CubicOwnerPair
variable {x y w z t : V} (R : CubicOwnerPair G K x y w z t)
include R

theorem distinct_missing_cubic_colours (hc : ¬ HasKColouring G K)
    (φ : ProperEdgeColouring (FanRoot G x y) K) {c m : Fin K}
    (hcR : c ∈ commonPresent φ) (hm : φ.Missing x m)
    (hf : φ.colour R.f ≠ c) :
    ∃ k l : Fin K, k ≠ l ∧ k ≠ c ∧ l ≠ c ∧ k ≠ m ∧ l ≠ m ∧
      φ.Missing y k ∧ φ.Missing y l ∧ φ.Missing t k ∧ φ.Missing z l := by
  classical
  have hxt : t ≠ x := by intro h; have ht := R.dt; rw [h,R.dx] at ht; omega
  have ht := φ.degree_add_fanMissing R.edge t
  simp only [hxt,R.hyt.symm,or_self,ite_false,Nat.add_zero] at ht
  have hz := φ.degree_add_fanMissing R.edge z
  simp only [R.g.ne.symm,R.hyz.symm,or_self,ite_false,Nat.add_zero] at hz
  have hdt := R.dt
  have hdz := R.dz
  obtain ⟨k,hk,hkn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({m} : Finset (Fin K)).card < (φ.retainedMissing univ t).card by simp; omega)
  obtain ⟨l,hl,hln⟩ := exists_mem_notMem_of_card_lt_card
    (show ({m} : Finset (Fin K)).card < (φ.retainedMissing univ z).card by simp; omega)
  have hkt := (mem_filter.mp hk).2
  have hlz := (mem_filter.mp hl).2
  have hkm : k ≠ m := by simpa using hkn
  have hlm : l ≠ m := by simpa using hln
  have hkc : k ≠ c := fun h => hkt R.d.symm ((φ.symmetric R.d.symm).trans ((R.retained_leg hc φ hcR hf).trans h.symm))
  have hlc : l ≠ c := fun h => hlz R.g.symm ((φ.symmetric R.g.symm).trans ((R.root_leg hc φ hcR).trans h.symm))
  have hky := R.low_missing_cubic hc φ hcR hm hkc hkm
  have hly := R.low_missing_cubic hc φ hcR hm hlc hlm
  have hkl : k ≠ l := fun h => R.no_shared_cubic_missing hc φ hcR hky hf (h.symm ▸ hlz) hkt
  exact ⟨k,l,hkl,hkc,hlc,hkm,hlm,hky,hly,hkt,hlz⟩

/-- A full root with a low leg and a retained cubic support with
a low leg cannot coexist. Two actual recolourings of the root
leg and two complete Kempe exchanges prove the contradiction. -/
theorem retained_impossible (hc : ¬ HasKColouring G K)
    (φ : ProperEdgeColouring (FanRoot G x y) K)
    {c : Fin K} (hcR : c ∈ commonPresent φ)
    (hf : φ.colour R.f ≠ c) : False := by
  classical
  let m := φ.colour R.f
  have hm := R.retained_stem_missing hc φ hcR hf
  obtain ⟨ψ,hC,hmx,hmz,hfcol⟩ := R.normalize_root_low hc φ hcR hm
  have hf' : ψ.colour R.f ≠ c := hfcol.trans_ne hf
  have hg := R.root_leg hc ψ hC
  have hd := R.retained_leg hc ψ hC hf'
  have hzt := R.low_distinct hc ψ hC hf'
  have htx : t ≠ x := by intro h; have ht := R.dt; rw [h,R.dx] at ht; omega
  have hzx := R.g.ne.symm
  have hwy := R.f.ne.symm
  have hwz : w ≠ z := by intro h; have hw := R.dw; have hz := R.dz; rw [h] at hw; omega
  have hfy : s(y,w) ≠ s(x,z) := quartic_pair_ne R.edge.ne.symm R.hyz
  have hdy : s(w,t) ≠ s(x,z) := quartic_pair_ne R.hxw.symm hwz
  obtain ⟨k,l,hkl,hkc,hlc,hkm,hlm,hky,hly,hkt,hlz⟩ :=
    R.distinct_missing_cubic_colours hc ψ hC hmx hf'
  obtain ⟨ρ,hgρ,hkeep,hmiss,hxc,hzc⟩ := r46c_generic_recolour ψ R.g hmx hmz
  have hρxc : ρ.Missing x c := hg ▸ hxc
  have hρzc : ρ.Missing z c := hg ▸ hzc
  have hρky : ρ.Missing y k := hmiss (.inl hkm) hky
  have hρly : ρ.Missing y l := hmiss (.inl hlm) hly
  have hρkt : ρ.Missing t k := hmiss (.inl hkm) hkt
  have hρlz : ρ.Missing z l := hmiss (.inl hlm) hlz
  have hρf : ρ.colour R.f = m := (hkeep R.f hfy).trans hfcol
  have hρd : ρ.colour R.d = c := (hkeep R.d hdy).trans hd
  obtain ⟨hsepTx,hsepTy⟩ := r46c_generic_exterior_separation hc R.edge ρ htx R.hyt.symm
    hρxc hρky (.inr hρkt)
  obtain ⟨hsepZx,hsepZy⟩ := r46c_generic_exterior_separation hc R.edge ρ hzx R.hyz.symm
    hρxc hρky (.inl hρzc)
  have hroot := ρ.reachable_missing_of_uncolourable hc c k hρxc hρky
  let σ := ρ.kempeSwap c k y
  have hσxk : σ.Missing x k :=
    (ρ.missing_kempeSwap c k k y x hroot.symm).2 (by rw [Equiv.swap_apply_right]; exact hρxc)
  have hσyl : σ.Missing y l := missing_swap_fixed_colour ρ c k l y y hlc hkl.symm hρly
  have hσzl : σ.Missing z l := (ρ.missing_kempeSwap_of_not_reachable c k l y z (fun h => hsepZy h.symm)).2 hρlz
  have hσyk : ¬ σ.Missing y k := by
    intro h
    have h' := (ρ.missing_kempeSwap c k k y y SimpleGraph.Reachable.rfl).1 h
    rw [Equiv.swap_apply_right] at h'
    exact hc ⟨ρ.restoreEdge c hρxc h'⟩
  have hσg : σ.colour R.g = m := by
    rw [ρ.kempeSwap_colour_of_reachable c k R.g hroot.symm,hgρ,
      Equiv.swap_apply_of_ne_of_ne (fun h => hf (h : m = c)) hkm.symm]
  have hσf : σ.colour R.f = m := by
    rw [ρ.kempeSwap_colour_of_reachable c k R.f SimpleGraph.Reachable.rfl,hρf,
      Equiv.swap_apply_of_ne_of_ne (fun h => hf (h : m = c)) hkm.symm]
  have hσd : σ.colour R.d = c := by
    have htw : (ρ.twoColour c k).Reachable t w :=
      (show (ρ.twoColour c k).Adj t w from ⟨R.d.symm,.inl ((ρ.symmetric R.d.symm).trans hρd)⟩).reachable
    have hsep : ¬ (ρ.twoColour c k).Reachable y w := fun h => hsepTy (htw.trans h.symm)
    exact (ρ.kempeSwap_colour_of_not_reachable c k R.d hsep).trans hρd
  obtain ⟨hsepX,hsepY⟩ := r46c_generic_exterior_separation hc R.edge σ hzx R.hyz.symm
    hσxk hσyl (.inr hσzl)
  let τ := σ.kempeSwap k l z
  have hτxk : τ.Missing x k :=
    (σ.missing_kempeSwap_of_not_reachable k l k z x hsepX).2 hσxk
  have hτzk : τ.Missing z k :=
    (σ.missing_kempeSwap k l k z z SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hσzl)
  have hτyk : ¬ τ.Missing y k := fun h => hσyk
    ((σ.missing_kempeSwap_of_not_reachable k l k z y hsepY).1 h)
  have hτg : τ.colour R.g = m := (σ.kempeSwap_colour_of_not_reachable k l R.g hsepX).trans hσg
  have hτf : τ.colour R.f = m := (σ.kempeSwap_colour_of_not_reachable k l R.f hsepY).trans hσf
  have hτd : τ.colour R.d = c := by
    by_cases hr : (σ.twoColour k l).Reachable z w
    · rw [σ.kempeSwap_colour_of_reachable k l R.d hr,hσd,
        Equiv.swap_apply_of_ne_of_ne hkc.symm hlc.symm]
    · exact (σ.kempeSwap_colour_of_not_reachable k l R.d hr).trans hσd
  obtain ⟨χ,hχg,hkeep',_,_,_⟩ := r46c_generic_recolour τ R.g hτxk hτzk
  have hχyk : ¬ χ.Missing y k := by
    intro h
    apply hτyk
    intro v ed he
    exact h ed ((hkeep' ed (quartic_pair_ne R.edge.ne.symm R.hyz)).trans he)
  have hχxk : ¬ χ.Missing x k := fun h => h R.g hχg
  have hχf : χ.colour R.f = m := (hkeep' R.f hfy).trans hτf
  have hχd : χ.colour R.d = c := (hkeep' R.d hdy).trans hτd
  have h := retained_low_leg hc R.edge R.dx R.dy R.hk R.dt R.hxw htx.symm R.hyt
    χ (show k ∈ commonPresent χ from mem_filter.mpr ⟨mem_univ _,hχxk,hχyk⟩) R.f R.d (hχf.trans_ne hkm.symm)
  exact hkc (h.symm.trans hχd)

/-- The other cubic neighbour need not initially be retained.
Recolouring the root low leg makes a common stem retained. -/
theorem impossible (hc : ¬ HasKColouring G K)
    (hdel : HasKColouring (FanRoot G x y) K) : False := by
  classical
  obtain ⟨φ⟩ := hdel
  obtain ⟨c,he⟩ := near_common_unique hc R.edge (by rw [R.dx,R.dy]) φ
  have hcR : c ∈ commonPresent φ := by rw [he]; simp
  have hpx := (mem_filter.mp hcR).2.1
  by_cases hf : φ.colour R.f ≠ c
  · exact R.retained_impossible hc φ hcR hf
  have hfc : φ.colour R.f = c := by by_contra h; exact hf h
  have hx := φ.degree_add_fanMissing R.edge x
  simp only [R.dx,true_or,ite_true] at hx
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ x).card by omega)
  have hmx := (mem_filter.mp hm).2
  have hmc : m ≠ c := fun h => hpx (h ▸ hmx)
  obtain ⟨ψ,hC,hmx',hmz',hf'⟩ := R.normalize_root_low hc φ hcR hmx
  obtain ⟨ρ,hg,hkeep,_,_,_⟩ := r46c_generic_recolour ψ R.g hmx' hmz'
  have hρxm : ¬ ρ.Missing x m := fun h => h R.g hg
  have hρym : ¬ ρ.Missing y m := by
    intro h
    have hψym : ¬ ψ.Missing y m := fun h' => hc ⟨ψ.restoreEdge m hmx' h'⟩
    apply hψym
    intro v ed he
    exact h ed ((hkeep ed (quartic_pair_ne R.edge.ne.symm R.hyz)).trans he)
  have hmR : m ∈ commonPresent ρ := mem_filter.mpr ⟨mem_univ _,hρxm,hρym⟩
  have hρf : ρ.colour R.f = c :=
    (hkeep R.f (quartic_pair_ne R.edge.ne.symm R.hyz)).trans (hf'.trans hfc)
  exact R.retained_impossible hc ρ hmR (hρf.trans_ne hmc.symm)

end CubicOwnerPair
end Main7A2.Lean1CubicPrivacy
#print axioms Main7A2.Lean1CubicPrivacy.CubicOwnerPair.distinct_missing_cubic_colours
#print axioms Main7A2.Lean1CubicPrivacy.CubicOwnerPair.retained_impossible
#print axioms Main7A2.Lean1CubicPrivacy.CubicOwnerPair.impossible
