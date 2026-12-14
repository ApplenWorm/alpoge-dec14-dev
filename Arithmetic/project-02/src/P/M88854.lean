import P.M97857
import P.M04593

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem v359387.mul {k K : Type} [Field k] [Field K] [Algebra k K] {X : Frame k K} {w r : ℕ} {f : Fin r → K}
    (h : v359387 X w f) {c : Matrix (Fin r) (Fin r) k} (hc : c.det ≠ 0) : v359387 X w fun i => ∑ j, c i j • f j := by
  have hi : LinearIndependent k fun i => ∑ j, c i j • f j := by
    have h1 := (Matrix.linearIndependent_rows_iff_isUnit (A := c)).mpr
      ((Matrix.isUnit_iff_isUnit_det c).mpr (Ne.isUnit hc))
    exact h1.map' (Fintype.linearCombination k f)
      (LinearMap.ker_eq_bot.mpr h.1.fintypeLinearCombination_injective)
  refine ⟨hi, ?_⟩
  rw [← h.2]
  have := FiniteDimensional.span_of_finite k (Set.finite_range f)
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [finrank_span_eq_card hi, finrank_span_eq_card h.1]

theorem w082514 : w017910 := by
  intro sp en no k K _ _ _ _ g n₀ n₁ m s r N L L' L₁ z X b e u hf hm hL' hL₁ A q c hc
  obtain ⟨M, Q, hQ⟩ := en k K X s b hf.branch L
  obtain ⟨M', Q', hQ'⟩ := en k K X s b hf.branch L'
  obtain ⟨M₁, Q₁, hQ₁⟩ := en k K X s b hf.branch L₁
  obtain ⟨⟨f₁, h₁⟩, h⟩ := v059528 sp X hf.w236986 hf.low.1
  obtain ⟨f, h⟩ := h m hm
  obtain ⟨σ', f', a1, a2⟩ := (no k K X s b hf.branch L' m M' Q' _ f (by omega) hL' hQ' (v359387.v509008 h) h).1
  obtain ⟨σ₁, f₁', w747348, w583709⟩ := (no k K X s b hf.branch L₁ 1 M₁ Q₁ _ f₁ one_pos hL₁ hQ₁ (v359387.v509008 h₁) h₁).1
  have hw := (w622321 n₀ n₁).2.2.2.2
  have w570428 (f : Fin (dim g (2 * n₀ + n₁ + 1)) → K) (h : v359387 X _ f) :=
    no k K X s b hf.branch L _ M Q _ f (Nat.succ_pos _) hf.w253013.1 hQ (v359387.v509008 h) h
  obtain ⟨σ, e', c1, c2⟩ := (w570428 _ (hf.basis _ hw).1).1
  have hb (ν w) (hw : w ∈ v673867 n₀ n₁) := v359387.mul (hf.basis w hw).1 ((hc ν).2 w hw)
  exact ⟨M, M', M₁, σ, σ', σ₁, f', f₁', Q, Q', Q₁, ⟨hf.low.1, hf.low.2.1, hf.low.2.2, hm⟩, hf.w236986, hf.branch,
    ⟨hQ, hQ', hQ₁⟩, ⟨hf.w253013.1, hL', hL₁⟩, fun ν => ⟨(hc ν).1, ((w570428 _ (hb ν _ hw)).2 σ e' c1 c2).1, hb ν⟩, ⟨a1, w747348⟩,
    a2, w583709⟩

end w439130.w893729.v999155
