import Main7A2.R67COddFactorCritical
import Main7A2.AuditR91MarkedThreeResidual
import Main7A2.AuditGeneralNearTight
import Main7A2.R46CGenericPivot
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
namespace NearSeven
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V}

def GoodSevenSlots (G : SimpleGraph V) [DecidableRel G.Adj] (s x : V) : Finset V :=
  (G.neighborFinset s).filter (fun w => w ≠ x ∧ G.degree w = 7 ∧
    ∀ z, z ≠ s → z ≠ x → G.Adj w z → 6 ≤ G.degree z)

/-- Here x is the five-degree leaf and y the five-degree centre. -/
structure Root (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) where
  edge : G.Adj x y
  dx : G.degree x = 5
  dy : G.degree y = 5

variable (R : Root G x y)

structure Table (G : SimpleGraph V) (x y : V) where
  col : ProperEdgeColouring (FanRoot G x y) 7
  gamma : Fin 7
  px : ¬ col.Missing x gamma
  py : ¬ col.Missing y gamma

include R

theorem palette (hG : ¬ HasKColouring G 7) (T : Table G x y) {a : Fin 7}
    (ha : a ≠ T.gamma) : T.col.Missing x a ∨ T.col.Missing y a := by
  classical
  obtain ⟨c,hc⟩ := AuditGeneralPalette.near_common_unique hG R.edge
    (by rw [R.dx,R.dy]) T.col
  have hg : T.gamma ∈ AuditGeneralPalette.commonPresent T.col :=
    mem_filter.mpr ⟨mem_univ _,T.px,T.py⟩
  rw [hc,mem_singleton] at hg
  by_contra hn
  push Not at hn
  have ha' : a ∈ AuditGeneralPalette.commonPresent T.col :=
    mem_filter.mpr ⟨mem_univ _,hn.1,hn.2⟩
  rw [hc,mem_singleton] at ha'
  exact ha (ha'.trans hg.symm)

/-- Fact 1(1), vacancy part, via the actual six-colour kernel. -/
theorem stem_missing_only (hG : ¬ HasKColouring G 7) (T : Table G x y)
    {z : V} (hzx : z ≠ x) (hzy : z ≠ y)
    (f : (FanRoot G x y).Adj y z) (hf : T.col.colour f ≠ T.gamma)
    {a : Fin 7} (hm : T.col.Missing z a) : a = T.gamma := by
  classical
  by_contra hn
  let K := (univ : Finset (Fin 7)).erase T.gamma
  let H := T.col.rootedRetention K
  have hret : H.Adj y z := .inl ⟨f,mem_erase.mpr ⟨hf,mem_univ _⟩⟩
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sy,fy⟩ :=
    AuditGeneralPalette.near_tight_kernel hG R.edge
      (by rw [R.dx,R.dy]) (by rw [R.dx]; decide) (by rw [R.dy]; decide)
      T.col T.gamma T.px T.py
  have hfull := fy z hret hzx
  have hle : F.degree z ≤ H.degree z := SimpleGraph.degree_le_of_le hFH
  have hcnt := T.col.degree_rootedRetention_add_missing K R.edge z
  simp only [hzx,hzy,or_self,ite_false,Nat.add_zero] at hcnt
  have hk : K.card = 6 := by simp [K]
  rw [hk] at hcnt
  have hpos : 0 < (T.col.retainedMissing K z).card :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_erase.mpr ⟨hn,mem_univ _⟩,hm⟩⟩
  change H.degree z + _ = _ at hcnt
  omega

/-- Any strong arm on a noncommon stem is itself common-coloured.
This is Fact 1(2) for the low-end configurations in Lemma 2.11. -/
theorem strong_arm (hG : ¬ HasKColouring G 7) (T : Table G x y)
    {z t : V} (hzx : z ≠ x) (htx : t ≠ x) (hty : t ≠ y)
    (ht : G.degree t ≤ 5)
    (f : (FanRoot G x y).Adj y z) (g : (FanRoot G x y).Adj z t)
    (hf : T.col.colour f ≠ T.gamma) : T.col.colour g = T.gamma :=
  AuditGeneralPalette.near_tight_low_arm hG R.edge (by rw [R.dx,R.dy])
    (by rw [R.dx]; decide) (by rw [R.dy]; decide) (by omega)
    hzx.symm htx.symm hty.symm T.col T.gamma T.px T.py f g hf

/-- A retained stem's sole vacancy is linked to the root missing
the other colour, except for the stem colour itself. -/
theorem stem_link (hG : ¬ HasKColouring G 7) (T : Table G x y)
    {z r : V} (hzx : z ≠ x) (hzy : z ≠ y)
    (f : (FanRoot G x y).Adj y z) (hf : T.col.colour f ≠ T.gamma)
    (hz : T.col.Missing z T.gamma) {a : Fin 7}
    (ha : a ≠ T.gamma) (haf : a ≠ T.col.colour f)
    (hr : r = x ∨ r = y) (hm : T.col.Missing r a) :
    (T.col.twoColour T.gamma a).Reachable z r := by
  classical
  by_contra hn
  let ψ := T.col.kempeSwap T.gamma a z
  have hroot (v : V) (hv : v = x ∨ v = y) : ¬ ψ.Missing v T.gamma := by
    have hp : ¬ T.col.Missing v T.gamma := by rcases hv with rfl | rfl; exact T.px; exact T.py
    by_cases h : (T.col.twoColour T.gamma a).Reachable z v
    · intro hmiss
      have h' := (T.col.missing_kempeSwap T.gamma a T.gamma z v h).1 hmiss
      rw [Equiv.swap_apply_left] at h'
      have he : v = r := by
        by_contra hne
        rcases hv with rfl | rfl <;> rcases hr with rfl | rfl
        · exact hne rfl
        · exact hG ⟨T.col.restoreEdge a h' hm⟩
        · exact hG ⟨T.col.restoreEdge a hm h'⟩
        · exact hne rfl
      exact hn (he ▸ h)
    · exact fun hmiss => hp ((T.col.missing_kempeSwap_of_not_reachable T.gamma a T.gamma z v h).1 hmiss)
  let U : Table G x y := ⟨ψ,T.gamma,hroot x (.inl rfl),hroot y (.inr rfl)⟩
  have hfU : U.col.colour f = T.col.colour f := by
    change ψ.colour f = T.col.colour f
    by_cases hl : (T.col.twoColour T.gamma a).Reachable z y
    · rw [T.col.kempeSwap_colour_of_reachable _ _ f hl,Equiv.swap_apply_of_ne_of_ne hf haf.symm]
    · exact T.col.kempeSwap_colour_of_not_reachable _ _ f hl
  have hmU : U.col.Missing z a :=
    (T.col.missing_kempeSwap T.gamma a a z z SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hz)
  exact ha (stem_missing_only R hG U hzx hzy f (hfU.trans_ne hf) hmU)

end NearSeven
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.NearSeven.palette
#print axioms Main7A2.AuditSpecial.NearSeven.stem_missing_only
#print axioms Main7A2.AuditSpecial.NearSeven.strong_arm
#print axioms Main7A2.AuditSpecial.NearSeven.stem_link
