import P.M69477

noncomputable section

namespace w439130.w893729.Inter

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem w769162 : w219740 := by
  intro k hF hN hA L Ω F _ _ _ _ _ _ t ht ι _ s hs0 J _ κ _ s' m φ σ Φ E c hs hs' hσ hφ hE hd hc hcs
  obtain ⟨h0, h1⟩ := hA L Ω F t ht ι s hs0 J κ s' m φ σ Φ E c hs hs' hσ hφ hE hd hc
  have h := k.w453110 ht
  have hp : ∀ (x : w877358 Ω F) (a : F), a ≠ 0 →
      w053154 (fun b : w267866 L t => w553964 (b.1 (x.val (a / x.v901826 ^ x.v121985 a)))) 0 :=
    fun x a ha => h.product _ (w376332 k.w482450 x ha).2.2
  have e := w053154.le h
    ((w053154.v078602 h E.support fun x _ => ((hp x σ hσ.1).v121055 h (w751682 hF ht hs0 x)).v305283 h (E x)).add h
      (w053154.v972620 h ((w574403 Ω s).v957260 : ℝ) ⟨hcs, rfl⟩))
    ((w053154.v078602 h (w095070 Ω s σ).support fun x _ => ((hp x φ hφ).v121055 h (w053154.v078602 h Finset.univ fun j _ =>
      (w751682 hF ht (hs' j).1 x).v305283 h (m j))).v305283 h (w095070 Ω s σ x)).add h
      ((w107876 k hN ht hs0 hσ.1 hσ.2.1).v972620 h ((∑ j, m j * (w574403 Ω (s' j)).v957260 : ℤ) : ℝ))) h1
  refine ⟨h0, le_of_eq_of_le (by simp [Finsupp.sum]) (e.trans_eq ?_)⟩
  simp only [v952775, Finsupp.sum, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Int.cast_sum, Int.cast_mul,
    zero_sub, mul_neg, Finset.sum_neg_distrib, neg_neg]
  rw [Finset.sum_comm]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

end w439130.w893729.Inter
