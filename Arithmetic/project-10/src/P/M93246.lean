module
public import P.M58766

@[expose] public section

namespace w387988.w007212

open w387988.w304991 WeierstrassCurve

private lemma w941141 (A B : ℤ) : (w923474 A B).Δ = -16 * (w160820 A B : ℚ) := by
  simp only [w923474, w160820, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  push_cast
  ring

private lemma w818424 (hinv : w936069)
    {E E' : WeierstrassCurve ℚ} (h : w708565 E = w708565 E') :
    v579723 E = v579723 E' := by
  obtain ⟨C, hC⟩ := Quotient.exact h
  rw [← hC, hinv]

theorem w410404 : w570965 := by
  intro hex huniq hinv hfac X
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨A, B⟩ ⟨w418967, hD, hX⟩
    refine ⟨w923474 A B, rfl, ?_, ?_⟩
    · rw [w941141]
      exact mul_ne_zero (by norm_num) (by exact_mod_cast hD)
    · rwa [hfac A B w418967 hD]
  · rintro ⟨A, B⟩ ⟨w418967, -, -⟩ ⟨A', B'⟩ ⟨w532387, -, -⟩ h
    obtain ⟨rfl, rfl⟩ := huniq A B A' B' w418967 w532387 h
    rfl
  · rintro _ ⟨E, rfl, hE, hX⟩
    obtain ⟨A, B, w418967, hD, w005232⟩ := hex E hE
    refine ⟨(A, B), ⟨w418967, hD, ?_⟩, w005232⟩
    rwa [← hfac A B w418967 hD, w818424 hinv w005232]

end w387988.w007212
