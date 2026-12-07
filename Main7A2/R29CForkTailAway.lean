import Main7A2.R29CForkTailRefill

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
variable {x y u s t : V} {a b c d : Fin k}

/-- First final orientation: the alpha/gamma component of the new root
avoids x. Two actual Kempe exchanges yield the two-colour refill patch. -/
theorem fork_tail_away (φ : ProperEdgeColouring (FanRoot G u s) k)
    (hG : ¬ HasKColouring G k)
    (e : (FanRoot G u s).Adj x y) (f : (FanRoot G u s).Adj y u)
    (g : (FanRoot G u s).Adj s t)
    (he : φ.colour e = b) (hf : φ.colour f = d) (hg : φ.colour g = b)
    (hua : φ.Missing u a) (htc : φ.Missing t c) (hta : φ.Missing t a)
    (hxc : φ.Missing x c) (hxd : φ.Missing x d)
    (hsd : φ.Missing s d) (htd : φ.Missing t d)
    (hxu : x ≠ u) (hxs : x ≠ s) (hys : y ≠ s)
    (hut : u ≠ t) (hxt : x ≠ t)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hsep : ¬ (φ.twoColour a c).Reachable u x) : False := by
  let ψ := φ.kempeSwap a c u
  have huc : ψ.Missing u c := (φ.missing_kempeSwap a c c u u
    SimpleGraph.Reachable.rfl).2 (by rw [Equiv.swap_apply_right]; exact hua)
  have hxc' : ψ.Missing x c :=
    (φ.missing_kempeSwap_of_not_reachable a c c u x hsep).2 hxc
  have htc' : ψ.Missing t c := by
    by_cases hr : (φ.twoColour a c).Reachable u t
    · exact (φ.missing_kempeSwap a c c u t hr).2
        (by rw [Equiv.swap_apply_right]; exact hta)
    · exact (φ.missing_kempeSwap_of_not_reachable a c c u t hr).2 htc
  have hxd' := missing_swap_fixed_colour φ a c d u x had.symm hcd.symm hxd
  have hsd' := missing_swap_fixed_colour φ a c d u s had.symm hcd.symm hsd
  have htd' := missing_swap_fixed_colour φ a c d u t had.symm hcd.symm htd
  have he' : ψ.colour e = b :=
    (swap_colour_fixed φ a c u e (fun h => hab (h.symm.trans he)) (fun h => hbc (he.symm.trans h))).trans he
  have hf' : ψ.colour f = d :=
    (swap_colour_fixed φ a c u f (fun h => had (h.symm.trans hf)) (fun h => hcd (h.symm.trans hf))).trans hf
  have hg' : ψ.colour g = b :=
    (swap_colour_fixed φ a c u g (fun h => hab (h.symm.trans hg)) (fun h => hbc (hg.symm.trans h))).trans hg
  have hsep' := recolour_bridge_excludes ψ hG g hg' huc htc' hsd' htd'
    hcd.symm hbd.symm hut hxu.symm hxt.symm hxc'
  let χ := ψ.kempeSwap c b x
  have he'' : χ.colour e = c := by
    change (ψ.kempeSwap c b x).colour e = c
    rw [ψ.kempeSwap_colour_of_reachable c b e SimpleGraph.Reachable.rfl,
      he',Equiv.swap_apply_right]
  have hf'' : χ.colour f = d :=
    (swap_colour_fixed ψ c b x f (fun h => hcd (h.symm.trans hf')) (fun h => hbd (h.symm.trans hf'))).trans hf'
  have huc' : χ.Missing u c :=
    (ψ.missing_kempeSwap_of_not_reachable c b c x u (fun h => hsep' h.symm)).2 huc
  have hxd'' := missing_swap_fixed_colour ψ c b d x x hcd.symm hbd.symm hxd'
  have hsd'' := missing_swap_fixed_colour ψ c b d x s hcd.symm hbd.symm hsd'
  exact fork_tail_first_refill χ hG e f he'' hf'' hxd'' huc' hsd''
    hxu hxs hys hcd

end Main7A2
#print axioms Main7A2.fork_tail_away
