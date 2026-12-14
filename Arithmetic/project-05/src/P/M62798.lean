module
public import P.M77832
public import P.M39498
public import P.M46373
public import P.M13382

@[expose] public section

noncomputable section
namespace w387988.w607049

theorem w904178 {K : Type} [Field K] [CharZero K]
    (A : Subalgebra ℚ K) (hA : A.FG) (hK : ∀ x : K, ∃ p ∈ A, ∃ q ∈ A, x = p / q) {s : K}
    (h : ¬ IsIntegral A s⁻¹) :
    ∃ (O : ValuationSubring K) (δ : Derivation ℚ K K),
      (∀ a ∈ A, a ∈ O) ∧ (∀ a ∈ A, δ a ∈ O) ∧ δ s / s ∉ O := by
  obtain ⟨n, T, q, v, R, B, e, hT, hq, hvs, w008990, hR, hB, hBe, w847921, hunit, hAB⟩ :=
    w688115 A hA hK h
  have w544230 : R ≤ B := fun r hr =>
    (hB r).mpr (isIntegral_algebraMap (R := R) (A := K) (x := ⟨r, hr⟩))
  obtain ⟨d, hdR, w490760, w877104⟩ :=
    w635057 _ T hT q hq v R B e hR w544230 hBe w847921
  obtain ⟨h1, h2⟩ :=
    w154805 v R B w544230 w847921 (fun b hb => (hB b).mp hb) hunit d hdR w490760
      w008990 w877104
  obtain ⟨δ, w887109, w223827⟩ := w209609 v (B : Set K) d _ h1 h2
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hvs
  have hvs' : v s < 1 := by
    rw [map_inv₀] at hvs
    exact (one_lt_inv₀ ((Valuation.pos_iff v).mpr hs0)).mp hvs
  refine ⟨v.valuationSubring, δ,
    fun a ha => (v.mem_valuationSubring_iff a).mpr (w847921 a (hAB a ha)),
    fun a ha => (v.mem_valuationSubring_iff _).mpr (w887109 a (hAB a ha)), ?_⟩
  rw [v.mem_valuationSubring_iff]
  exact not_le.mpr (w223827 s hs0 hvs')

end w387988.w607049
