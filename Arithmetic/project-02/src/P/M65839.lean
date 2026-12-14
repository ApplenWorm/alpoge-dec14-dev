import P.M76444

noncomputable section

namespace w439130.w893729.v425721

open Filter Module w848704
open scoped Classical

theorem w522186 : w348969 := by
  intro P I U K _ _ _ φ κ _ a hφ _ S T hS hT f hf
  obtain ⟨s, hsS, hs0⟩ := hS
  obtain ⟨t, htT, w846707⟩ := hT
  filter_upwards [w369218 hφ hf, hφ.v915263 hs0, hφ.v915263 w846707] with i hi hsi hti
  intro E _ _ _ T' w660186
  have hS := (P.sum E T' S (fun x : S => φ i x) fun x => w660186 x (Finset.mem_union_left _ x.2)).1
    fun h => hsi (congrFun h ⟨s, hsS⟩)
  have hT := (P.sum E T' T (fun x : T => φ i x) fun x => w660186 x (Finset.mem_union_right _ x.2)).1
    fun h => hti (congrFun h ⟨t, htT⟩)
  have hfe : (fun v => f ⟨w687479, φ i, v⟩) =
      fun v => Real.log (⨆ x : S, v (φ i x)) - Real.log (⨆ x : T, v (φ i x)) := funext hi
  refine ⟨?_, ?_⟩
  · refine (hS.1.union hT.1).subset fun v w573381 => ?_
    rw [Function.mem_support, hi] at w573381
    exact Function.support_sub (fun v => Real.log (⨆ x : S, T'.fin v (φ i x)))
      (fun v => Real.log (⨆ x : T, T'.fin v (φ i x))) w573381
  · rw [hfe]
    have hsum : ∀ g h : AbsoluteValue w687479 ℝ → ℝ, (Function.support fun v => g (T'.fin v)).Finite →
        (Function.support fun v => h (T'.fin v)).Finite →
        T'.v333875 (fun v => g v - h v) = T'.v333875 g - T'.v333875 h := by
      intro g h hg hh
      simp only [Ext.v333875, mul_sub, Finset.sum_sub_distrib, finsum_sub_distrib hg hh]
      ring
    rw [hsum _ _ hS.1 hT.1, hS.2, hT.2]
    simp only [v840495]
    ring

end w439130.w893729.v425721
