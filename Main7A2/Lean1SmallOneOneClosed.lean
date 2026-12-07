import Main7A2.Lean1SmallOneOneReduction
import Mathlib.Tactic.FinCases
open Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.Lean1SmallEight
set_option linter.unnecessarySimpa false
open Main7 Main7A2.Lean1R1Physical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem degree_of_layer {v : V} {d : Nat} (h : v∈layer G d) :
    G.degree v=d := (mem_filter.mp h).2

/-- Relabel the eight actual vertices and transport the checked colouring.
Only forbidden edges are needed; no assumption that the host equals
the template is imposed. -/
theorem one_one_colourable
    (x a : V) (hx : layer G 3={x}) (ha : layer G 4={a})
    (hmin : ∀ v, 3≤G.degree v) (hmax : ∀ v, G.degree v≤6)
    (hQ : (layer G 6).card≤5)
    (hloose : (row G x).card=3)
    (hval : ∀ q∈row G x, 4≤count G (layer G 6) q)
    (hfive : ∀ v∈layer G 5, 2+(if G.Adj v a then 1 else 0)≤count G (layer G 6) v)
    (hpriv : ∃ p q : V, p≠q ∧ p∈row G x ∧ q∈row G x ∧ ¬G.Adj a p ∧ ¬G.Adj a q) :
    HasKColouring G 6 := by
  classical
  obtain ⟨hQ5,hB1,hA3⟩ := one_one_order_eight G x a hx ha hmin hmax hQ hloose hval hfive hpriv
  let Q := layer G 6
  let R := row G x
  obtain ⟨b,hb⟩ := card_eq_one.mp hB1
  obtain ⟨p,q,hpq,hp,hq,hap,haq⟩ := hpriv
  have dx : G.degree x=3 := degree_of_layer G (by rw [hx]; simp)
  have da : G.degree a=4 := degree_of_layer G (by rw [ha]; simp)
  have db : G.degree b=5 := degree_of_layer G (by rw [hb]; simp)
  have hxa : x≠a := by intro e; rw [e] at dx; omega
  have hxb : x≠b := by intro e; rw [e] at dx; omega
  have hab : a≠b := by intro e; rw [e] at da; omega
  have hR : R⊆Q := fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
  have hrow : R=G.neighborFinset x := eq_of_subset_of_card_le (filter_subset _ _) (by
    rw [G.card_neighborFinset_eq_degree,dx]; exact hloose.ge)
  have hpair : ({p,q}:Finset V)⊆R := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact hp
    · exact hq
  have hrem : (R\({p,q}:Finset V)).card=1 := by
    rw [card_sdiff_of_subset hpair,card_pair hpq]
    exact congrArg (fun n : Nat => n-2) hloose
  obtain ⟨t,ht⟩ := card_eq_one.mp hrem
  have htR : t∈R := (mem_sdiff.mp (show t∈R\({p,q}:Finset V) by rw [ht]; simp)).1
  have htNot : t∉({p,q}:Finset V) :=
    (mem_sdiff.mp (show t∈R\({p,q}:Finset V) by rw [ht]; simp)).2
  have htQ := hR htR
  have hpt : p≠t := fun e => htNot (by simp [←e])
  have hqt : q≠t := fun e => htNot (by simp [←e])
  have hR3 : R={p,q,t} := by
    have h := sdiff_union_of_subset hpair
    rw [ht] at h
    rw [←h]
    ext v
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  have hQR : (Q\R).card=2 := by
    rw [card_sdiff_of_subset hR]
    change (layer G 6).card-(row G x).card=2
    omega
  obtain ⟨u,v,huv,huvset⟩ := card_eq_two.mp hQR
  have hu : u∈Q\R := by rw [huvset]; simp
  have hv : v∈Q\R := by rw [huvset]; simp
  have hQ5set : Q={p,q,t,u,v} := by
    have h := sdiff_union_of_subset hR
    rw [huvset,hR3] at h
    rw [←h]
    ext w
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  have hpQ := hR hp
  have hqQ := hR hq
  have hdu := degree_of_layer G (mem_sdiff.mp hu).1
  have hdv := degree_of_layer G (mem_sdiff.mp hv).1
  have hdp := degree_of_layer G hpQ
  have hdq := degree_of_layer G hqQ
  have hdt := degree_of_layer G htQ
  have hxu : ¬G.Adj x u := fun e => (mem_sdiff.mp hu).2 (hrow ▸ (G.mem_neighborFinset x u).2 e)
  have hxv : ¬G.Adj x v := fun e => (mem_sdiff.mp hv).2 (hrow ▸ (G.mem_neighborFinset x v).2 e)
  have hxlow (w : V) (hd : G.degree w<6) : ¬G.Adj x w := by
    intro e
    have hw : w∈R := hrow ▸ (G.mem_neighborFinset x w).2 e
    have h := degree_of_layer G (hR hw)
    omega
  have hxaE := hxlow a (by omega)
  have hxbE := hxlow b (by omega)
  have hArow : row G a=Q\({p,q}:Finset V) := by
    have hs : ({p,q}:Finset V)⊆Q := hpair.trans hR
    have hsub : row G a⊆Q\({p,q}:Finset V) := by
      intro w hw
      obtain ⟨hn,hd⟩ := mem_filter.mp hw
      have e := (G.mem_neighborFinset a w).1 hn
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,?_⟩
      intro h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact hap e
      · exact haq e
    apply eq_of_subset_of_card_le hsub
    rw [card_sdiff_of_subset hs,card_pair hpq]
    change (layer G 6).card-2≤(row G a).card
    omega
  have hat : G.Adj a t := by
    have hm : t∈row G a := by rw [hArow]; exact mem_sdiff.mpr ⟨htQ,htNot⟩
    exact (G.mem_neighborFinset a t).1 (mem_filter.mp hm).1
  have hxt : G.Adj x t := (G.mem_neighborFinset x t).1 (hrow ▸ htR)
  have hbt : ¬G.Adj b t := by
    intro e
    let L : Finset V := {x,a,b}
    have hL : Disjoint L Q := by
      apply disjoint_left.mpr
      intro w hw hwQ
      have hd := degree_of_layer G hwQ
      simp only [L,mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl <;> omega
    have hcnt : count G L t=3 := by
      have hF : L.filter (G.Adj t)=L := by
        apply filter_eq_self.mpr
        intro w hw
        simp only [L,mem_insert,mem_singleton] at hw
        rcases hw with rfl|rfl|rfl
        · exact hxt.symm
        · exact hat.symm
        · exact e.symm
      unfold count
      rw [hF]
      simp [L,hxa,hxb,hab]
    have hqcnt : 4≤count G Q t := hval t htR
    have hsum := count_disjoint G L Q hL t
    have hle : count G (L∪Q) t≤count G univ t :=
      card_le_card (filter_subset_filter _ (subset_univ _))
    rw [hsum,hcnt,count_univ,hdt] at hle
    omega
  let f : Fin 8 → V := fun i =>
    if i=0 then x else if i=1 then a else if i=2 then b else
    if i=3 then p else if i=4 then q else if i=5 then t else if i=6 then u else v
  have hsurj : Function.Surjective f := by
    intro w
    have hd : G.degree w=3 ∨ G.degree w=4 ∨ G.degree w=5 ∨ G.degree w=6 := by
      have h := hmin w
      have h' := hmax w
      omega
    rcases hd with hd|hd|hd|hd
    · have hm : w∈layer G 3 := mem_filter.mpr ⟨mem_univ _,hd⟩
      rw [hx,mem_singleton] at hm
      subst w
      exact ⟨0,by simp [f]⟩
    · have hm : w∈layer G 4 := mem_filter.mpr ⟨mem_univ _,hd⟩
      rw [ha,mem_singleton] at hm
      subst w
      exact ⟨1,by simp [f]⟩
    · have hm : w∈layer G 5 := mem_filter.mpr ⟨mem_univ _,hd⟩
      rw [hb,mem_singleton] at hm
      subst w
      exact ⟨2,by simp [f]⟩
    · have hm : w∈Q := mem_filter.mpr ⟨mem_univ _,hd⟩
      rw [hQ5set] at hm
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl
      · exact ⟨3,by simp [f]⟩
      · exact ⟨4,by simp [f]⟩
      · exact ⟨5,by simp [f]⟩
      · exact ⟨6,by simp [f]⟩
      · exact ⟨7,by simp [f]⟩
  have hrev (i j : Fin 8) (e : G.Adj (f i) (f j)) : template.Adj i j := by
    have hxa' : ¬G.Adj a x := fun e => hxaE e.symm
    have hxb' : ¬G.Adj b x := fun e => hxbE e.symm
    have hxu' : ¬G.Adj u x := fun e => hxu e.symm
    have hxv' : ¬G.Adj v x := fun e => hxv e.symm
    have hap' : ¬G.Adj p a := fun e => hap e.symm
    have haq' : ¬G.Adj q a := fun e => haq e.symm
    have hbt' : ¬G.Adj t b := fun e => hbt e.symm
    fin_cases i <;> fin_cases j <;>
      first | (change edgeColourCode _ _ < 6; decide) |
        (exfalso; simpa [f,hxaE,hxa',hxbE,hxb',hxu,hxu',hxv,hxv',hap,hap',haq,haq',hbt,hbt'] using e)
  let g : V → Fin 8 := fun w => Classical.choose (hsurj w)
  have hg : ∀ w, f (g w)=w := fun w => Classical.choose_spec (hsurj w)
  apply colour_of_embedding G g
  · intro w z he
    exact (hg w).symm.trans ((congrArg f he).trans (hg z))
  · intro w z e
    apply hrev
    rwa [hg,hg]
end Main7A2.Lean1SmallEight
#print axioms Main7A2.Lean1SmallEight.one_one_colourable
