module
public import P.M73945

@[expose] public section

namespace w387988

open w351061 PowerSeries WeierstrassCurve Filter Topology

private lemma w382761 (f : ℂ → ℂ) :
    constantCoeff (w186983 f) = f 0 := by
  simp [w186983]

private lemma w385889 (x : ℂ⟦X⟧) (q : Polynomial ℂ) :
    HahnSeries.ofPowerSeries ℤ ℂ (Polynomial.aeval x q) =
      Polynomial.aeval (HahnSeries.ofPowerSeries ℤ ℂ x) q := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => simp [hq, hr]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, algebraMap_eq, map_mul, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_eq_algebraMap, map_pow, mul_eq_mul_right_iff, pow_eq_zero_iff', ne_eq]
    left
    ext n
    simp [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply]

private lemma w424083 {p : ℕ} {j₀ a b : ℤ} {l : ℕ} {θ : ℂ} (hp : p.Prime)
    (h : w036597 p j₀ a b l θ) : ¬ p ∣ l := by
  intro hl
  have hl' : (p : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr hl
  have h1 : (p : ℤ) ∣ 1 := by
    rcases h with ⟨⟨-, -, -, h⟩ | ⟨-, -, -, h⟩, -⟩
    · exact (Int.dvd_add_right (dvd_pow hl' two_ne_zero)).mp h
    · exact (Int.dvd_add_right (dvd_add (dvd_pow hl' two_ne_zero) hl')).mp h
  have : p ∣ 1 := by exact_mod_cast h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem w393898 : w618659 := by
  intro w733108 w512967 hMod w683842 w706663 w215302 w164660 p j₀ a b l θ T x₁ w777010 φ hp w729210 w691869
    hT hx₁ w250994 w836948 hφ
  classical
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases w691869 with ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩
    · exact Or.inr h
    · exact Or.inl h
  choose! f hf using w733108 j₀ p T x₁ hj hp w729210 hT hx₁
  obtain ⟨F, S, hF, w733848, w292498, w852667, w748697, hS⟩ := w512967 j₀ p T f hj hp w729210 hT hf
  obtain ⟨w991512, -, w087706⟩ := hS.self_of_nhds
  have w159769 : 0 < l % p := Nat.pos_of_ne_zero fun h ↦
    w424083 hp w691869 (Nat.dvd_of_mod_eq_zero h)
  have w987086 : l % p < p := Nat.mod_lt _ hp.pos
  have w294159 : l • T = (l % p) • T := by rw [← hT, mod_addOrderOf_nsmul]
  have w285604 : l • S 0 = (l % p) • S 0 := by rw [← w991512, mod_addOrderOf_nsmul]
  have w124633 : x₁ = w186983 (f 1) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [← hx₁, ← (hf 1 one_pos hp.one_lt).2, one_smul]
  have w016053 : w777010 = w186983 (f (l % p)) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [← w250994, ← (hf _ w159769 w987086).2, w294159]
  have w706694 : (l • S 0).xRep 0 = w551388 j₀ θ ((S 0).xRep 0) := by
    have h1 := w087706 1 one_pos hp.one_lt
    rw [one_smul] at h1
    rw [w285604, w087706 _ w159769 w987086, h1, ← w382761 (f (l % p)), ← w016053, w836948,
      w124633, w382761]
  obtain ⟨τ, τ₀, A, B, C', D, w242663, w517240, w242877, w551961, w557112, w095346, hfix, w729220⟩ :=
    hMod j₀ p S f a b l θ hj hp w729210 w691869 (fun k hk hk' ↦ (hf k hk hk').1)
      (hS.mono fun t ht ↦ ⟨ht.1, ht.2.2⟩) w706694
  have w647476 : 0 < A * D - B * C' := by rw [w557112]; exact_mod_cast hp.pos
  obtain ⟨ψ, w293929, w774950, w329750, hiso⟩ := w683842 j₀ τ₀ A B C' D hj w242663 w517240 w095346 w647476 hfix
  have w799057 := w215302 (j₀ : ℂ) ψ τ₀ A B C' D w242663 w647476 w095346 w293929 w329750 hiso
  have w280033 := w164660 (j₀ : ℂ) (deriv ψ 0) ψ w293929 w774950 rfl w799057
  have w736210 : w420111 (w362772 j₀ (0 : ℂ)) = j₀ := by
    rw [← w729220.self_of_nhds.1, w551961, w095346]
  have w965594 : Tendsto τ (𝓝 0) (𝓝 τ₀) := w551961 ▸ w242877.tendsto
  have w267664 : ∀ᶠ t in 𝓝 (0 : ℂ),
      F t = (j₀ : ℂ) + ψ ((fun t : ℂ ↦ w420111 (w362772 j₀ t)) t - j₀) := by
    filter_upwards [hS, w729220, w965594.eventually w329750] with t h1 h2 h3
    rw [h1.2.1, ← h2.2, h3, h2.1]
  have w886106 : ∀ μ : ℕ, ∃ g : ℂ⟦X⟧, w186983 F - C (j₀ : ℂ) -
      Polynomial.aeval (w186983 (fun t : ℂ ↦ w420111 (w362772 j₀ t)) - C (j₀ : ℂ))
        (trunc μ φ) =
      (w186983 (fun t : ℂ ↦ w420111 (w362772 j₀ t)) - C (j₀ : ℂ)) ^ μ * g := by
    intro μ
    obtain ⟨g, hg⟩ := hφ.2 μ
    refine ⟨g, HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_⟩
    have hc : HahnSeries.ofPowerSeries ℤ ℂ (C (j₀ : ℂ)) = (j₀ : LaurentSeries ℂ) := by
      rw [show C (j₀ : ℂ) = ((j₀ : ℤ) : ℂ⟦X⟧) from map_intCast C j₀, map_intCast]
    simp only [map_sub, map_mul, map_pow, w385889, w733848, w852667, hc]
    exact hg
  have w520599 := w706663 (j₀ : ℂ) F (fun t : ℂ ↦ w420111 (w362772 j₀ t)) ψ φ hF w292498 w293929 w736210
    w748697 w267664 w886106
  rw [w520599, w280033.2.1]
  exact w280033

end w387988
