module

public import P.M63071
public import P.M05345

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w058697.w398332

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w202314 {w : w883580.w178017} {sc : w816080} {g : w566519} {i₀ kl w202795 m Q q' : ℕ} [NeZero Q] [NeZero q']
    (hmn : m ≤ sc.n) (hK : i₀ + w202795 ≤ g.K) (w034466 : w332475 w sc g i₀ kl w202795 m Q) (hsq : w332475 w sc g i₀ kl w202795 m q')
    (row : ℕ) : ∀ (a : ℕ → ℝ → ℝ≥0), w883580.w849085 sc.n a → g.w616240 a →
      (∀ j μ, a j μ ≤ w298231 g i₀ kl w202795 m row j μ) →
      (∀ (Q'' : ℕ) [NeZero Q''], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q'' → Real.log Q'' ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.w514595 sc Q'' a)) ∧
      (∃ ζ : w551197 w sc Q a, w648824.w464626 ζ) ∧ (∃ ζ : w551197 w sc q' a, w648824.w464626 ζ) := by
  intro a ha hon hle
  have hz : ∀ j, m ≤ j → a j = 0 := by
    intro j hj
    funext μ
    have h := hle j μ
    have hs : w298231 g i₀ kl w202795 m row j μ = 0 := by
      unfold w298231
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      omega
    rw [hs] at h
    exact nonpos_iff_eq_zero.mp h
  have hst : w883580.w849085 m a := ⟨ha.1, ha.2.1, ha.2.2.1, hz⟩
  have w254759 := (w036835 (kl := kl) (row := row) hK hmn).2.2
  have h1 : ∀ j μ, a j μ ≤ 1 := by
    intro j μ
    refine (hle j μ).trans ?_
    rcases w254759 j μ with h | h <;> rw [h]
    exact zero_le_one
  have hsupp : ∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + w202795), μ ∈ g.w158275 i := by
    intro j μ w713276
    have hs : w298231 g i₀ kl w202795 m row j μ ≠ 0 := by
      intro h0
      exact w713276 (nonpos_iff_eq_zero.mp ((hle j μ).trans h0.le))
    unfold w298231 at hs
    obtain ⟨i, hi, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨i, hi, ?_⟩
    by_contra hμ
    apply hne'
    split_ifs
    · exact Set.indicator_of_notMem hμ _
    · rfl
  obtain ⟨w365556, hQ⟩ := w034466 a hst hon h1 hsupp
  exact ⟨w365556, hQ, (hsq a hst hon h1 hsupp).2⟩

end w920300.v193216.w058697.w398332
