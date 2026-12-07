import Main7A2.R29CForkTailAway

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
variable {x y u s t r z : V} {a b c d : Fin k}

/-- Second final orientation: if the new root component reaches x, the
other terminal must be outside it. A short saturated arm is switched,
then the original bridge is recoloured and the root is restored. -/
theorem fork_tail_toward (φ : ProperEdgeColouring (FanRoot G u s) k)
    (hG : ¬ HasKColouring G k)
    (g : (FanRoot G u s).Adj s t)
    (j : (FanRoot G u s).Adj u r)
    (l : (FanRoot G u s).Adj r z)
    (hg : φ.colour g = b) (hj : φ.colour j = b) (hl : φ.colour l = c)
    (hua : φ.Missing u a) (hta : φ.Missing t a) (htc : φ.Missing t c)
    (hxc : φ.Missing x c)
    (hsd : φ.Missing s d) (htd : φ.Missing t d)
    (hza : φ.Missing z a) (hzb : φ.Missing z b)
    (hux : u ≠ x) (huz : u ≠ z) (hxz : x ≠ z)
    (hut : u ≠ t) (hzt : z ≠ t)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hlink : (φ.twoColour a c).Reachable u x) : False := by
  have hsep := linked_opposite_excludes_same φ hux huz hxz hua hxc hza hlink
  let ψ := φ.kempeSwap a c z
  have hua' : ψ.Missing u a :=
    (φ.missing_kempeSwap_of_not_reachable a c a z u (fun h => hsep h.symm)).2 hua
  have hta' : ψ.Missing t a := by
    by_cases hr : (φ.twoColour a c).Reachable z t
    · exact (φ.missing_kempeSwap a c a z t hr).2
        (by rw [Equiv.swap_apply_left]; exact htc)
    · exact (φ.missing_kempeSwap_of_not_reachable a c a z t hr).2 hta
  have hzb' := missing_swap_fixed_colour φ a c b z z hab.symm hbc hzb
  have hg' : ψ.colour g = b :=
    (swap_colour_fixed φ a c z g (fun h => hab (h.symm.trans hg))
      (fun h => hbc (hg.symm.trans h))).trans hg
  have hj' : ψ.colour j = b :=
    (swap_colour_fixed φ a c z j (fun h => hab (h.symm.trans hj))
      (fun h => hbc (hj.symm.trans h))).trans hj
  have hl' : ψ.colour l = a := by
    change (φ.kempeSwap a c z).colour l = a
    have hr : (φ.twoColour a c).Reachable z r :=
      (show (φ.twoColour a c).Adj r z from ⟨l,Or.inr hl⟩).symm.reachable
    rw [φ.kempeSwap_colour_of_reachable a c l hr,hl,Equiv.swap_apply_right]
  have huz' : (ψ.twoColour a b).Reachable u z :=
    (show (ψ.twoColour a b).Adj u r from ⟨j,Or.inr hj'⟩).reachable.trans
      (show (ψ.twoColour a b).Adj r z from ⟨l,Or.inl hl'⟩).reachable
  have hsep' := linked_opposite_excludes_same ψ huz hut hzt hua' hzb' hta' huz'
  have hsout : ¬ (ψ.twoColour a b).Reachable u s := fun h =>
    hsep' (h.trans (show (ψ.twoColour a b).Adj s t from ⟨g,Or.inr hg'⟩).reachable)
  let χ := ψ.kempeSwap a b u
  have hub : χ.Missing u b :=
    (ψ.missing_kempeSwap a b b u u SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hua')
  have hg'' : χ.colour g = b :=
    (ψ.kempeSwap_colour_of_not_reachable a b g hsout).trans hg'
  have hsd' := missing_swap_fixed_colour φ a c d z s had.symm hcd.symm hsd
  have htd' := missing_swap_fixed_colour φ a c d z t had.symm hcd.symm htd
  have hsd'' := missing_swap_fixed_colour ψ a b d u s had.symm hbd.symm hsd'
  have htd'' := missing_swap_fixed_colour ψ a b d u t had.symm hbd.symm htd'
  let P := FanRoot G u s
  let H := FanRoot P s t
  have hHP : H ≤ P := fun _ _ h => (fanRoot_adj_iff.mp h).1
  let ρ := χ.restrict hHP
  have hsD : ρ.Missing s d := fun _ e => hsd'' (hHP e)
  have htD : ρ.Missing t d := fun _ e => htd'' (hHP e)
  have hsB : ρ.Missing s b := by
    rw [← hg'']
    exact missing_of_restrict_cut χ hHP g (fun h => (fanRoot_adj_iff.mp h).2 rfl)
  let η := ρ.restoreEdge d hsD htD
  have hsB' : η.Missing s b :=
    restoreEdge_missing_other ρ d b hsD htD hsB hbd.symm
  have huB' : η.Missing u b :=
    restoreEdge_missing_other ρ d b hsD htD (fun _ e => hub (hHP e)) hbd.symm
  exact hG ⟨η.restoreEdge b huB' hsB'⟩

/-- Full two-orientation tail of the fork after the root has moved
from xy to us. No condition on which endpoint is reached is left. -/
theorem fork_tail_impossible (φ : ProperEdgeColouring (FanRoot G u s) k)
    (hG : ¬ HasKColouring G k)
    (hnd : [x,y,u,s,t,r,z].Nodup)
    (e : (FanRoot G u s).Adj x y) (f : (FanRoot G u s).Adj y u)
    (g : (FanRoot G u s).Adj s t) (j : (FanRoot G u s).Adj u r)
    (l : (FanRoot G u s).Adj r z)
    (he : φ.colour e = b) (hf : φ.colour f = d)
    (hg : φ.colour g = b) (hj : φ.colour j = b) (hl : φ.colour l = c)
    (hua : φ.Missing u a) (hta : φ.Missing t a) (htc : φ.Missing t c)
    (hxc : φ.Missing x c) (hxd : φ.Missing x d)
    (hsd : φ.Missing s d) (htd : φ.Missing t d)
    (hza : φ.Missing z a) (hzb : φ.Missing z b)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at hnd
  by_cases h : (φ.twoColour a c).Reachable u x
  · exact fork_tail_toward φ hG g j l hg hj hl hua hta htc hxc hsd htd hza hzb
      (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)
      hab hac had hbc hbd hcd h
  · exact fork_tail_away φ hG e f g he hf hg hua htc hta hxc hxd hsd htd
      (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)
      hab hac had hbc hbd hcd h

end Main7A2
#print axioms Main7A2.fork_tail_toward
#print axioms Main7A2.fork_tail_impossible
