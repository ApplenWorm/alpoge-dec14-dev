import P.M20832

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial NumberField
open w439130.v896959 (w168457)
open w439130.E.w735106 (w056039 w844196 w568198 w147868 w582906 w455204 w927159 w093005 w885182 w029735 w232697 w451514 w024830 w529005)

private theorem v508280 {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (w513829 : 0 < J)
    (h : w168457 x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ w168457 x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 w513829
  linarith

theorem w917853 (hH : w291650) (hW : w399559) (hP : w816906) : w118186 := by
  intro F _ _ ι _ n s k _ hn hnk hs J z u g τ γ M w513829 hz hu hM w354958
  have w551961 : ∀ l, 0 ≤ τ l := fun l => v508280 w513829 (hz l).1
  exact ⟨w551961, (hW ι n s k τ u hn hnk fun l => ⟨w551961 l, (hz l).2⟩).2.1,
    hP hH F ι n s k hn hnk hs J z u g τ γ M w513829 hz hu hM w354958⟩

theorem w956220 (hN : w780754) (hH : w291650) (hO : w289893) (w601425 : w827347) (hSC : w280023) : w148616 := by
  intro hT F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c w513829 hz w766263 hq w423175 hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨w632629, -, w036682, w985724, hQq, w669174⟩ := hN hT F k Q' q J hk w513829 hq w423175
  have hz' : ∀ l, w168457 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, v508280 w632629 (hz l).1, (hz l).2⟩
  have w494166 := hO F ι n s k hn hnk Q' J z u τ q c w632629 hq w985724 hz'
  have w200317 := w601425 hH F ι n s k hn hnk Q' J z u τ q c w632629 hq w985724 hQq hz' (fun j => (w766263 j j.2).1)
  have w539375 := hSC hH F ι n s k hn hnk Q' J z u τ q c w632629 hq w985724 hQq w669174 hz' (fun j => w766263 j j.2)
    (fun j => hc j j.2)
  refine ⟨?_, w036682⟩
  rintro (l | ⟨⟩ | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact w494166.1 l
  · exact w494166.2
  · fin_cases a
    · exact w200317 j 0 (Or.inl rfl)
    · exact w200317 j 1 (Or.inr rfl)
    · exact w539375 j 2 (Or.inl rfl)
    · exact w539375 j 3 (Or.inr rfl)

theorem w137577 (hS : w879171) (hV : w084592) : w316820 := by
  intro F _ _ ι κ _ _ n s k _ _ hn hnk _ w993658 Q' J z ρ u τ q c w513829 hQ hτ hρ hq
  obtain ⟨w307406, w618899⟩ := hV F ι κ n s k J z ρ u τ q c hq fun i => (hρ i).2
  exact ⟨fun i => ⟨hS F ι κ n s k hn hnk w993658 Q' J ρ u τ w513829 hQ hτ (fun i => (hρ i).1) i, w307406 i⟩, w618899⟩

theorem w192533 (hM : w885836) (hW : w744728) : w380016 := by
  intro F _ _ ι κ _ _ n s k τ ρ u R _ σ hτ hρ
  refine ⟨?_, hW F ι κ n k τ ρ R σ hτ hρ⟩
  rintro (i | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hM ι s (𝓞 F) R σ (w927159 n k τ) (w479713 n k τ ρ i) (ρ i)
  · fin_cases a <;> simp [w126728]

end w439130.w906888.w735106
