import Main7A2.R29CForkTailClosed

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
variable {x y u s t r z : V} {a b c d : Fin k}

/-- The intermediate fork after migration. Its two successive exchanges
are now fully determined by the bridge link and root endpoint exclusion. -/
theorem fork_migrated_impossible (φ : ProperEdgeColouring (FanRoot G u s) k)
    (hG : ¬ HasKColouring G k)
    (hnd : [x,y,u,s,t,r,z].Nodup)
    (e : (FanRoot G u s).Adj x y) (f : (FanRoot G u s).Adj y u)
    (g : (FanRoot G u s).Adj s t) (j : (FanRoot G u s).Adj u r)
    (l : (FanRoot G u s).Adj r z)
    (he : φ.colour e = a) (hf : φ.colour f = d)
    (hg : φ.colour g = b) (hj : φ.colour j = b) (hl : φ.colour l = c)
    (hua : φ.Missing u a) (hta : φ.Missing t a) (htc : φ.Missing t c)
    (hxb : φ.Missing x b) (hxc : φ.Missing x c)
    (hsd : φ.Missing s d) (htd : φ.Missing t d)
    (hza : φ.Missing z a) (hzb : φ.Missing z b) (hzd : φ.Missing z d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  have hn := hnd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at hn
  have hlink := recolour_bridge_link φ hG g hg hua hsd htd had.symm hbd.symm
  have hxu : x ≠ u := by tauto
  have hut : u ≠ t := by tauto
  have hxt : x ≠ t := by tauto
  have hsep := linked_missing_excludes_opposite φ hut hxu.symm hxt.symm hua hta hxb hlink
  have htx : ¬ (φ.twoColour a b).Reachable x t :=
    fun h => hsep (hlink.trans h.symm)
  have hsx : ¬ (φ.twoColour a b).Reachable x s := fun h =>
    htx (h.trans (show (φ.twoColour a b).Adj s t from ⟨g,Or.inr hg⟩).reachable)
  let ψ := φ.kempeSwap a b x
  have he' : ψ.colour e = b := by
    change (φ.kempeSwap a b x).colour e = b
    rw [φ.kempeSwap_colour_of_reachable a b e SimpleGraph.Reachable.rfl,
      he,Equiv.swap_apply_left]
  have hf' : ψ.colour f = d :=
    (swap_colour_fixed φ a b x f (fun h => had (h.symm.trans hf))
      (fun h => hbd (h.symm.trans hf))).trans hf
  have hg' : ψ.colour g = b :=
    (φ.kempeSwap_colour_of_not_reachable a b g hsx).trans hg
  have hj' : ψ.colour j = b :=
    (φ.kempeSwap_colour_of_not_reachable a b j (fun h => hsep h.symm)).trans hj
  have hl' : ψ.colour l = c :=
    (swap_colour_fixed φ a b x l (fun h => hac (h.symm.trans hl))
      (fun h => hbc (h.symm.trans hl))).trans hl
  have hua' : ψ.Missing u a :=
    (φ.missing_kempeSwap_of_not_reachable a b a x u (fun h => hsep h.symm)).2 hua
  have hta' : ψ.Missing t a :=
    (φ.missing_kempeSwap_of_not_reachable a b a x t htx).2 hta
  have hxa' : ψ.Missing x a :=
    (φ.missing_kempeSwap a b a x x SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hxb)
  have hxc' := missing_swap_fixed_colour φ a b c x x hac.symm hbc.symm hxc
  have htc' := missing_swap_fixed_colour φ a b c x t hac.symm hbc.symm htc
  have hsd' := missing_swap_fixed_colour φ a b d x s had.symm hbd.symm hsd
  have htd' := missing_swap_fixed_colour φ a b d x t had.symm hbd.symm htd
  have hzd' := missing_swap_fixed_colour φ a b d x z had.symm hbd.symm hzd
  have hza' : ψ.Missing z a := by
    by_cases h : (φ.twoColour a b).Reachable x z
    · exact (φ.missing_kempeSwap a b a x z h).2
        (by rw [Equiv.swap_apply_left]; exact hzb)
    · exact (φ.missing_kempeSwap_of_not_reachable a b a x z h).2 hza
  have hzb' : ψ.Missing z b := by
    by_cases h : (φ.twoColour a b).Reachable x z
    · exact (φ.missing_kempeSwap a b b x z h).2
        (by rw [Equiv.swap_apply_right]; exact hza)
    · exact (φ.missing_kempeSwap_of_not_reachable a b b x z h).2 hzb
  have hroot := ψ.reachable_missing_of_uncolourable hG a d hua' hsd'
  have hnX := linked_opposite_excludes_same ψ (u:=u) (v:=s) (w:=x)
    (by tauto) (by tauto) (by tauto) hua' hsd' hxa' hroot
  have hnS : ¬ (ψ.twoColour a d).Reachable x s := fun h => hnX (hroot.trans h.symm)
  have hyout : ¬ (ψ.twoColour a d).Reachable x y := fun h =>
    hnX ((show (ψ.twoColour a d).Adj y u from ⟨f,Or.inr hf'⟩).symm.reachable.trans h.symm)
  let χ := ψ.kempeSwap a d x
  have he'' : χ.colour e = b :=
    (swap_colour_fixed ψ a d x e (fun h => hab (h.symm.trans he'))
      (fun h => hbd (he'.symm.trans h))).trans he'
  have hf'' : χ.colour f = d :=
    (ψ.kempeSwap_colour_of_not_reachable a d f hyout).trans hf'
  have hg'' : χ.colour g = b :=
    (swap_colour_fixed ψ a d x g (fun h => hab (h.symm.trans hg'))
      (fun h => hbd (hg'.symm.trans h))).trans hg'
  have hj'' : χ.colour j = b :=
    (swap_colour_fixed ψ a d x j (fun h => hab (h.symm.trans hj'))
      (fun h => hbd (hj'.symm.trans h))).trans hj'
  have hl'' : χ.colour l = c :=
    (swap_colour_fixed ψ a d x l (fun h => hac (h.symm.trans hl'))
      (fun h => hcd (hl'.symm.trans h))).trans hl'
  have hua'' : χ.Missing u a :=
    (ψ.missing_kempeSwap_of_not_reachable a d a x u (fun h => hnX h.symm)).2 hua'
  have hsd'' : χ.Missing s d :=
    (ψ.missing_kempeSwap_of_not_reachable a d d x s hnS).2 hsd'
  have hxd'' : χ.Missing x d :=
    (ψ.missing_kempeSwap a d d x x SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hxa')
  have hta'' : χ.Missing t a := by
    by_cases h : (ψ.twoColour a d).Reachable x t
    · exact (ψ.missing_kempeSwap a d a x t h).2
        (by rw [Equiv.swap_apply_left]; exact htd')
    · exact (ψ.missing_kempeSwap_of_not_reachable a d a x t h).2 hta'
  have htd'' : χ.Missing t d := by
    by_cases h : (ψ.twoColour a d).Reachable x t
    · exact (ψ.missing_kempeSwap a d d x t h).2
        (by rw [Equiv.swap_apply_right]; exact hta')
    · exact (ψ.missing_kempeSwap_of_not_reachable a d d x t h).2 htd'
  have hza'' : χ.Missing z a := by
    by_cases h : (ψ.twoColour a d).Reachable x z
    · exact (ψ.missing_kempeSwap a d a x z h).2
        (by rw [Equiv.swap_apply_left]; exact hzd')
    · exact (ψ.missing_kempeSwap_of_not_reachable a d a x z h).2 hza'
  exact fork_tail_impossible χ hG hnd e f g j l he'' hf'' hg'' hj'' hl''
    hua'' hta'' (missing_swap_fixed_colour ψ a d c x t hac.symm hcd htc')
    (missing_swap_fixed_colour ψ a d c x x hac.symm hcd hxc') hxd''
    hsd'' htd'' hza'' (missing_swap_fixed_colour ψ a d b x z hab.symm hbd hzb')
    hab hac had hbc hbd hcd

end Main7A2
#print axioms Main7A2.fork_migrated_impossible
