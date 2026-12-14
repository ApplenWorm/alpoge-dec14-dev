import P.M09808
import P.M76857

noncomputable section

namespace w439130.w902588.Pair.w111220

open Module IntermediateField
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : v752461 L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ} {j : V ≃+ V'}
  {ν : w267866 L t → V → ℝ≥0} {ν' : w267866 L t → V' → ℝ≥0} {e : Fin r → V}

theorem w346499 (w748681 : w900823) (hG : v100803) (hbase : v696127 L t) (w895881 : w905897 N σ j ν ν' e)
    (w804747 : LinearIndependent Ω (j ∘ e)) (b : w267866 L t) (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) :
    Submodule.span Ω (v772921 N σ j ν ν' e b) = both Ω j e ∧ v885827 b.1 (w103188 N σ j ν ν' e b) (both Ω j e) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (w103188 N σ j ν ν' e b) (both Ω j e) = r * w824133 N σ b ∧
      ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ w103188 N σ j ν ν' e b p ∧
        Real.exp (-w824133 N σ b) * w103188 N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) := by
  have hM := w748681.mean L Ω t hbase
  obtain ⟨H, hH, w041700⟩ := w102847 N (w748681.degree L Ω t hbase V V V) b w895881.ind w895881.w129731
    (w895881.w246212.1 b) (w895881.value b)
  have hfe : ∀ i, ∑ l, H i l • e l ∈ Submodule.span Ω (Set.range e) := fun i =>
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have w596599 := w751417 w041700 w895881.ind hfe
  have w271409 := w897692 hM w895881 hcol hH w041700
  have w965367 := w751417 w271409 w804747 fun i => w020353 w895881 (hfe i)
  have w968356 : w824133 N σ b = b.v791575 N := by
    unfold w824133
    split_ifs with h
    · rfl
    · exact absurd hcol h
  obtain ⟨-, ⟨w, -, hw⟩, -⟩ := hM.w405995 N b
  obtain ⟨w398848, hw1, w725344⟩ := w725604 hM hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at w398848
  have w354342 : ((b.1 w : ℝ≥0) : ℝ) = Real.exp (-w824133 N σ b) := by rw [w968356, w725344]
  refine w591892 w596599 w965367 w354342 (by rw [w968356, hw])
    (w196116 hG (w748681.norm Ω (V × V') (V × V') b.1) w041700 w271409 hw0 hw1.le ?_ ?_ ?_)
  · intro k
    induction k using Fin.addCases with
    | left i =>
      simp only [w446290, Fin.append_left]
      exact w021613.mpr (Or.inl ⟨⟨H i, hH i, rfl⟩, rfl, (w041700.apply i).le, (w271409.apply i).le⟩)
    | right i =>
      simp only [w446290, Fin.append_right]
      refine w021613.mpr (Or.inr ⟨Submodule.smul_mem _ _ (hfe i), Submodule.zero_mem _, ?_⟩)
      rw [w430315.smul w041700 w (Submodule.subset_span ⟨i, rfl⟩), w041700.apply i, w271409.v558892, mul_one,
        max_eq_left zero_le, w354342]
  · rw [w596599, w965367]
    exact w455355 w895881 b
  · intro p hp
    rcases w021613.mp hp with ⟨w573381, h2, h3, -⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨a, haN, ha⟩ := w068002 N hH w041700.v548843 w573381
      refine ⟨a, fun i => σ (a i), Prod.ext ha ?_, fun i => ?_⟩
      · rw [h2, ha, map_sum]
        exact Finset.sum_congr rfl fun i _ => w895881.w144029 _ _
      · have hai : b.1 (a i) ≤ 1 := by
          have := w430315.v190449 w041700 a i
          rw [← ha] at this
          exact this.trans h3
        refine ⟨(hcol _ (haN i)).trans_le hai, ?_⟩
        rw [Valuation.map_sub_swap]
        exact w071392 hM hcol hw (haN i) hai
    · have hs : ν b p.1 ⊔ ν' b p.2 ≤ b.1 w := by
        rw [← w354342] at h3
        exact_mod_cast h3
      exact w494465 w041700 w271409 (w596599 ▸ h1) (w965367 ▸ h2) hs hw1.le

theorem w316216 (w748681 : w900823) (hG : v100803) (hbase : v696127 L t) (w895881 : w905897 N σ j ν ν' e)
    (w804747 : LinearIndependent Ω (j ∘ e)) (w902375 : w092911 ν' (Submodule.span Ω (Set.range (j ∘ e))))
    (b : w267866 L t) (hcol : ¬∀ c ∈ N.1, b.1 (σ c) = b.1 c) :
    Submodule.span Ω (v772921 N σ j ν ν' e b) = both Ω j e ∧ v885827 b.1 (w103188 N σ j ν ν' e b) (both Ω j e) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (w103188 N σ j ν ν' e b) (both Ω j e) = r * w824133 N σ b ∧
      ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ w103188 N σ j ν ν' e b p ∧
        Real.exp (-w824133 N σ b) * w103188 N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) := by
  obtain ⟨H, -, w041700⟩ := w102847 N (w748681.degree L Ω t hbase V V V) b w895881.ind w895881.w129731
    (w895881.w246212.1 b) (w895881.value b)
  have hfe : ∀ i, ∑ l, H i l • e l ∈ Submodule.span Ω (Set.range e) := fun i =>
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have w596599 := w751417 w041700 w895881.ind hfe
  obtain ⟨s, f', hs, w271409⟩ := w902375.1 b
  have hr : s = r := by
    have h1 := v885827.v596929 w271409 hs
    rw [finrank_span_eq_card w804747, Fintype.card_fin] at h1
    exact h1.symm
  subst hr
  have w968356 : w824133 N σ b = 0 := by
    unfold w824133
    split_ifs with h
    · exact absurd h hcol
    · rfl
  have w354342 : ((b.1 1 : ℝ≥0) : ℝ) = Real.exp (-w824133 N σ b) := by simp [w968356]
  refine w591892 w596599 hs w354342 (by rw [w968356, map_one, w094607])
    (w196116 hG (w748681.norm Ω (V × V') (V × V') b.1) w041700 w271409 one_ne_zero (map_one b.1).le ?_ ?_ ?_)
  · intro k
    induction k using Fin.addCases with
    | left i =>
      simp only [w446290, Fin.append_left]
      refine w021613.mpr (Or.inr ⟨hfe i, hs ▸ Submodule.subset_span ⟨i, rfl⟩, ?_⟩)
      rw [w041700.apply i, w271409.apply i, w968356]
      simp
    | right i =>
      simp only [w446290, Fin.append_right]
      refine w021613.mpr (Or.inr ⟨Submodule.smul_mem _ _ (hfe i), Submodule.zero_mem _, ?_⟩)
      rw [one_smul, w041700.apply i, w271409.v558892, w968356]
      simp
  · rw [w596599, hs]
    exact w455355 w895881 b
  · intro p hp
    have hmem := Submodule.mem_prod.mp (w455355 w895881 b hp)
    have hle : ν b p.1 ⊔ ν' b p.2 ≤ b.1 1 := by
      rw [map_one]
      rcases w021613.mp hp with ⟨-, -, h3, h4⟩ | ⟨-, -, h3⟩
      · exact max_le h3 h4
      · rw [w968356, neg_zero, Real.exp_zero] at h3
        exact_mod_cast h3
    exact w494465 w041700 w271409 (w596599 ▸ hmem.1) (hs ▸ hmem.2) hle (map_one b.1).le

end w439130.w902588.Pair.w111220

namespace w439130.w902588.Pair

open w111220

theorem w980449 : w418188 := by
  intro w748681 hG w272167 L Ω _ _ _ t hbase N σ V V' _ _ _ _ r j ν ν' e w895881 b
  obtain ⟨w804747, w902375, -⟩ := w272167 L Ω t hbase N σ V V' r j ν ν' e w895881
  by_cases hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c
  · exact w346499 w748681 hG hbase w895881 w804747 b hcol
  · exact w316216 w748681 hG hbase w895881 w804747 w902375 b hcol

end w439130.w902588.Pair
