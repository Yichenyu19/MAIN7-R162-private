import Main7A2.Lean1PureTwoCertificate
import Main7A2.Lean1PureTwoCubicLight
import Main7A2.Lean2EqualityFinalLight

open Finset Main7
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
set_option linter.unnecessarySimpa false
namespace Main7A2.Lean1PureTwo
open Main7A2.Lean1R1Physical
open Main7A2.Lean2Equality.Physical (tightCubics min_degree_two full_neighbours_two excess_layers all_loose_row)
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem three_elements (S : Finset V) (h : S.card=3) :
    ∃ p q r : V, S={p,q,r} := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<S.card by omega)
  obtain ⟨q,r,_,he⟩ := card_eq_two.mp (show (S.erase p).card=2 by rw [card_erase_of_mem hp,h])
  refine ⟨p,q,r,?_⟩
  rw [←insert_erase hp,he]

/-- The exact bad-density two-cubic branch, with no extra local
hypothesis and no dependence on the legacy orbit certificates. -/
theorem two_cubic_critical_impossible (hc : SixCritical G)
    (h2 : (layer G 2).card=0) (h3 : (layer G 3).card=2)
    (h4 : (layer G 4).card=0) (hT : (tightCubics G).card=0)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2) : False := by
  classical
  obtain ⟨x,z,hxz,hD⟩ := card_eq_two.mp h3
  have hx : G.degree x=3 := (mem_filter.mp (show x∈layer G 3 by rw [hD];simp)).2
  have hz : G.degree z=3 := (mem_filter.mp (show z∈layer G 3 by rw [hD];simp)).2
  have hmin (v : V) : 3≤G.degree v := by
    have hm := min_degree_two hc v
    by_contra hn
    have hd : G.degree v=2 := by omega
    have hp := card_pos.mpr (show (layer G 2).Nonempty from ⟨v,mem_filter.mpr ⟨mem_univ _,hd⟩⟩)
    omega
  have hQ : (layer G 6).card≤6 := by
    have he := excess_layers hc
    change 2*edgeCount G-5*vertexCount (V:=V)=
      ((layer G 6).card:ℤ)-3*(layer G 2).card-2*(layer G 3).card-(layer G 4).card at he
    omega
  have hX : (row G x).card=3 := all_loose_row hc hT x hx
  have hZ : (row G z).card=3 := all_loose_row hc hT z hz
  obtain ⟨hQ6,hB0,hdis,hcover⟩ := two_cubic_population hc hxz hD hmin h4 hX hZ hQ
    (fun v _ => full_neighbours_two hc v)
  obtain ⟨p,q,r,hXset⟩ := three_elements (row G x) hX
  obtain ⟨s,t,u,hZset⟩ := three_elements (row G z) hZ
  have hp : p∈row G x := by rw [hXset]; simp
  have hq : q∈row G x := by rw [hXset]; simp
  have hr : r∈row G x := by rw [hXset]; simp
  have hs : s∈row G z := by rw [hZset]; simp
  have ht : t∈row G z := by rw [hZset]; simp
  have hu : u∈row G z := by rw [hZset]; simp
  have hXrow : row G x=G.neighborFinset x := eq_of_subset_of_card_le (filter_subset _ _) (by
    rw [G.card_neighborFinset_eq_degree,hx,hX])
  have hZrow : row G z=G.neighborFinset z := eq_of_subset_of_card_le (filter_subset _ _) (by
    rw [G.card_neighborFinset_eq_degree,hz,hZ])
  have hnotX {v : V} (hv : v∈row G z) : ¬G.Adj x v :=
    fun e => (disjoint_left.mp hdis) (hXrow ▸ (G.mem_neighborFinset x v).2 e) hv
  have hnotZ {v : V} (hv : v∈row G x) : ¬G.Adj z v :=
    fun e => (disjoint_left.mp hdis) hv (hZrow ▸ (G.mem_neighborFinset z v).2 e)
  have hxzE : ¬G.Adj x z := by
    intro e
    have hm : z∈row G x := hXrow ▸ (G.mem_neighborFinset x z).2 e
    have h := (mem_filter.mp hm).2
    omega
  have hzxE : ¬G.Adj z x := fun e => hxzE e.symm
  let f : Fin 8 → V := fun i =>
    if i=0 then x else if i=1 then z else if i=2 then p else
    if i=3 then q else if i=4 then r else if i=5 then s else if i=6 then t else u
  have hsurj : Function.Surjective f := by
    intro v
    have hd : G.degree v=3 ∨ G.degree v=6 := by
      have h := hmin v
      have h' := hc.degree_le_six v
      have hnot (d : Nat) (hd : (layer G d).card=0) : G.degree v≠d := by
        intro e
        have hp := card_pos.mpr (show (layer G d).Nonempty from ⟨v,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
        omega
      have h4' := hnot 4 h4
      have h5' := hnot 5 hB0
      omega
    rcases hd with hd|hd
    · have hm : v∈layer G 3 := mem_filter.mpr ⟨mem_univ _,hd⟩
      rw [hD] at hm
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl
      · exact ⟨0,by simp [f]⟩
      · exact ⟨1,by simp [f]⟩
    · have hm : v∈layer G 6 := mem_filter.mpr ⟨mem_univ _,hd⟩
      rw [←hcover,hXset,hZset] at hm
      simp only [mem_union,mem_insert,mem_singleton] at hm
      rcases hm with (rfl|rfl|rfl)|(rfl|rfl|rfl)
      · exact ⟨2,by simp [f]⟩
      · exact ⟨3,by simp [f]⟩
      · exact ⟨4,by simp [f]⟩
      · exact ⟨5,by simp [f]⟩
      · exact ⟨6,by simp [f]⟩
      · exact ⟨7,by simp [f]⟩
  have hrev (i j : Fin 8) (e : G.Adj (f i) (f j)) : twoTemplate.Adj i j := by
    have hxs := hnotX hs
    have hxt := hnotX ht
    have hxu := hnotX hu
    have hsx : ¬G.Adj s x := fun e => hxs e.symm
    have htx : ¬G.Adj t x := fun e => hxt e.symm
    have hux : ¬G.Adj u x := fun e => hxu e.symm
    have hzp := hnotZ hp
    have hzq := hnotZ hq
    have hzr := hnotZ hr
    have hpz : ¬G.Adj p z := fun e => hzp e.symm
    have hqz : ¬G.Adj q z := fun e => hzq e.symm
    have hrz : ¬G.Adj r z := fun e => hzr e.symm
    fin_cases i <;> fin_cases j <;>
      first | (change twoCode _ _ < 6; decide) |
        (exfalso; simpa [f,hxzE,hzxE,hxs,hxt,hxu,hsx,htx,hux,hzp,hzq,hzr,hpz,hqz,hrz] using e)
  let g : V → Fin 8 := fun v => Classical.choose (hsurj v)
  have hg : ∀ v, f (g v)=v := fun v => Classical.choose_spec (hsurj v)
  apply hc.no_six_colour
  apply two_colour_of_embedding G g
  · intro v w h
    exact (hg v).symm.trans ((congrArg f h).trans (hg w))
  · intro v w e
    apply hrev
    rwa [hg,hg]

end Main7A2.Lean1PureTwo
#print axioms Main7A2.Lean1PureTwo.two_cubic_critical_impossible
