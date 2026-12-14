import P.M92743
import P.M50308

noncomputable section

namespace w439130.w680124

open v518328 V.w052580

section w615998

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def v903378 (A : Subalgebra k K) (O : ValuationSubring K) (hA : ∀ a : A, (a : K) ∈ O) :
    PrimeSpectrum A :=
  ⟨(IsLocalRing.maximalIdeal O).comap (((A.val : A →+* K)).codRestrict O hA), inferInstance⟩

theorem w806251 (A : Subalgebra k K) (O : ValuationSubring K)
    (hA : ∀ a : A, (a : K) ∈ O) :
    w730142 A (v903378 A O hA) ⊆ O := by
  rintro y ⟨s, hs, hsy⟩
  have hs1 : O.valuation (s : K) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (hA s)) (not_lt.1 fun hlt => hs ?_)
    exact Ideal.mem_comap.2 ((O.valuation_lt_one_iff _).2 hlt)
  have w516074 := (O.valuation_le_one_iff _).2 (hA ⟨_, hsy⟩)
  rw [map_mul, hs1, one_mul] at w516074
  exact (O.valuation_le_one_iff _).1 w516074

end w615998

variable {M : ℕ} (X : w379801 M)

open Classical in
def w469089 : v827334 ℚ X.K where
  M := M
  x b := if X.x b = 0 then 1 else X.x b
  x_zero := by simp [X.one]
  x_ne b := by
    by_cases h : X.x b = 0
    · simp [h]
    · simp [h]
  w501751 := by
    rw [eq_top_iff, ← X.top]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨b, rfl⟩
    by_cases h : X.x b = 0
    · rw [h]
      exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨b, by simp [h]⟩

theorem w901016 : w039833 := by
  intro w208019 w064394 w080602 M X w232560
  have hT : w502629 ℚ X.K X.n := ⟨X.x ∘ X.T, X.basis⟩
  refine w080602.1 ℚ X.K X.n hT fun _ => ?_
  obtain ⟨-, m, ω, w418712, hω⟩ := w232560
  obtain ⟨J, A, hA, hcov⟩ := w208019 ℚ X.K X.n hT ⟨w469089 X⟩
  refine ⟨hT, m, ω, w418712, fun i O hO => ?_⟩
  obtain ⟨j, hj⟩ := hcov O hO
  exact w048498 (w806251 (A j) O fun a => hj a a.2)
    (w064394 ℚ X.K X.n m (A j) (hA j) hT (ω i) (hω i) _)

end w439130.w680124
