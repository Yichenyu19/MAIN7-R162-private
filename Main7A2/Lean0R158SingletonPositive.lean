import Main7A2.Lean2R157SingletonFullHigh
import Main7A2.Lean1R143CoverageSingleton
import Main7A2.AuditR77R66SingleFiveClosed
import Main7A2.R78CMainGateway

open Main7 Finset Main7A2 Main7A2.AuditParity Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget Main7A2.Lean1R143 Main7A2.Lean0R147
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000
namespace Main7A2.Lean0R158
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem singleton_surplus_eq_charge (hc : SevenCritical G) (hS : defectSum G≤2)
    {x : V} (dx : G.degree x=5) (hfive : ∀ v,G.degree v=5→v=x) :
    CoverageSurplus (G:=G) {x}=clmzCharge G x := by
  classical
  have hA := singleton_five_set dx hfive
  have h := five_credit_identity hc hS (fun a b da db e => r44c_no_tight45 G hc hS db da e.symm)
  rw [hA,sum_singleton,card_singleton] at h
  have hs : CoverageSupport (G:=G) {x} ⊆ degreeClass G 7 := filter_subset _ _
  have hz (q : V) (hq : q∈degreeClass G 7) (hn : q∉CoverageSupport (G:=G) {x}) :
      FiveCredit G q=0 := by
    have he : ¬ G.Adj x q := by
      intro e
      apply hn
      apply mem_filter.mpr
      refine ⟨hq,?_⟩
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_singleton.mpr rfl,e⟩⟩
    have hz : ({x}:Finset V).filter (G.Adj q)=∅ := by
      ext v
      simp only [mem_filter,mem_singleton,notMem_empty,iff_false]
      rintro ⟨rfl,e⟩
      exact he e.symm
    simp [FiveCredit,r35c_neighboursIn_card,hA,hz]
  rw [← sum_subset hs hz] at h
  unfold CoverageSurplus
  rw [card_singleton]
  norm_num at h ⊢
  linarith

theorem singleton_positive_profiles (hc : SevenCritical G) (hS : defectSum G≤2)
    (x : V) (dx : G.degree x=5) (hfive : ∀ v,G.degree v=5→v=x)
    (hs : 0<((G.neighborFinset x).filter (fun v => G.degree v=6)).card) :
    let k := (degreeClass G 4).card
    let s := ((G.neighborFinset x).filter (fun v => G.degree v=6)).card
    let P := (ActualFiveReceivers G).card
    let N := (PrivateQuarticSupports G).card
    let b := (MixedOwned G).card
    let z := (ActualClean G).card
    (s=3 ∧ P=2 ∧ N=0 ∧ b=0 ∧ z=1 ∧ k=0) ∨
    (s=2 ∧ P=3 ∧ N=0 ∧ b=0 ∧ z=0 ∧ k=0) ∨
    (s=1 ∧ P=1 ∧ N=1 ∧ b=3 ∧ z=0 ∧ (k=1 ∨ k=2)) := by
  classical
  dsimp only
  let k := (degreeClass G 4).card
  let s := ((G.neighborFinset x).filter (fun v => G.degree v=6)).card
  let P := (ActualFiveReceivers G).card
  let N := (PrivateQuarticSupports G).card
  let b := (MixedOwned G).card
  let z := (ActualClean G).card
  let F := (fullNeighbours G x).card
  change 0<s at hs
  have hA := singleton_five_set dx hfive
  have hpriv := singleton_private_set dx hfive
  have hiso (v : V) (e : G.Adj x v) : G.degree v≠5 := fun h => e.ne (hfive v h).symm
  have hn4 (v : V) (e : G.Adj x v) : G.degree v≠4 := fun h => r44c_no_tight45 G hc hS h dx e.symm
  have hpart := r68_five_six_full_partition hc dx hn4 hiso
  change F+s=5 at hpart
  have hF := five_full_count_ge_two_R41 hc dx
  change 2≤F at hF
  have hPF := singleton_support_partition hc hS dx hfive
  change F=P+b at hPF
  have hchg := r98_small_five_charge hc hS (by simp [hA]) dx
  rw [hpriv] at hchg
  change clmzCharge G x = -1+(F:ℚ)/2+(P:ℚ)/2 at hchg
  have hbud := r97_exact_ordinary_budget hc hS
  rw [hA,sum_singleton] at hbud
  change clmzCharge G x+(z:ℚ)+(N:ℚ)/2=2 at hbud
  have hlev := r99_sigma_levels hc hS
  dsimp only at hlev
  rw [hA,sum_singleton] at hlev
  have hbound := r97_quartic_boundary_even hc hS
  change Even (N+b) ∧ 2*k≤N+b ∧ N+b≠2 at hbound
  have hinc := r97_quartic_incidence hc hS
  change 4*(k:ℤ)=(N:ℤ)+(b:ℤ)+2*((DoubleFull G).card:ℤ) at hinc
  have ht := r97_double_quartic_count hc hS
  change (DoubleFull G).card≤k at ht
  rcases hlev with h|h|h
  · have hsur := singleton_surplus_eq_charge hc hS dx hfive
    obtain ⟨hs3,hf2,hp2⟩ := (singleton_coverage_margin_rigidity hc hS dx hiso).2 (hsur.trans h)
    rw [hpriv] at hp2
    change s=3 at hs3
    change F=2 at hf2
    change P=2 at hp2
    have hbN : 2*z+N=2 := by
      have hh : 2*(z:ℚ)+(N:ℚ)=2 := by linarith
      exact_mod_cast hh
    have hb0 : b=0 := by omega
    have hN0 : N=0 := by omega
    exact Or.inl ⟨hs3,hp2,hN0,hb0,by omega,by omega⟩
  · have hp : F+P=5 := by
      have hh : (F:ℚ)+(P:ℚ)=5 := by linarith
      exact_mod_cast hh
    have hN : 2*z+N=1 := by
      have hh : 2*(z:ℚ)+(N:ℚ)=1 := by linarith
      exact_mod_cast hh
    exact Or.inr (Or.inr ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩)
  · have hp : F+P=6 := by
      have hh : (F:ℚ)+(P:ℚ)=6 := by linarith
      exact_mod_cast hh
    have hN : 2*z+N=0 := by
      have hh : 2*(z:ℚ)+(N:ℚ)=0 := by linarith
      exact_mod_cast hh
    exact Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩)

end Main7A2.Lean0R158
#print axioms Main7A2.Lean0R158.singleton_surplus_eq_charge
#print axioms Main7A2.Lean0R158.singleton_positive_profiles
