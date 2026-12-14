module
public import P.M01602

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w046419
open NumberField IsDedekindDomain
open scoped WithZero nonZeroDivisors

theorem w708520 (hT : w618542) (hG : w872920) (hD : w030460) : w046419 := by
  intro hU L K _ _ _ _ g l E w R u D ev hl w815067 hu w762077 hfin hR w000881 w575570 hstab
  obtain ⟨τ, w533035, w210116, w060693⟩ := hT L K g l E w R u D ev hl w815067 hR w000881 w575570 hstab
  have hR' : ∀ c : L, w.valuation L c ≤ 1 → algebraMap L K c ∈ R := fun c hc => (hR c hc).1
  have hlv : w.valuation L (l : L) < 1 := by
    simpa using (w.valuation_lt_one_iff_mem (l : 𝓞 L)).2 w815067
  have w308160 : (l : L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have w065503 : (l : L) ^ (E + 2) ≠ 0 := pow_ne_zero _ w308160
  let e : Fin g → (w.valuation L).integer := fun i => ⟨ev (u i), w000881 _⟩
  let U : Fin g → R := fun i => u i - w978319 R _ hR' (e i)
  let T : Fin g → K := fun i => ((u i : K) - algebraMap L K (ev (u i))) / (l : K) ^ (E + 2)
  have w194647 : (l : K) ^ (E + 2) = algebraMap L K ((l : L) ^ (E + 2)) := by simp
  have w971312 : T = fun i => ((u i : K) - algebraMap L K (ev (u i))) / algebraMap L K ((l : L) ^ (E + 2)) := by
    funext i
    exact congrArg (fun d => ((u i : K) - algebraMap L K (ev (u i))) / d) w194647
  have hUK : ∀ i, (U i : K) = algebraMap L K ((l : L) ^ (E + 2)) * T i := by
    intro i
    have : algebraMap L K ((l : L) ^ (E + 2)) ≠ 0 := (map_ne_zero _).2 w065503
    simp only [U, T, w194647]
    field_simp
    rfl
  have w619907 : ∀ i, τ (U i) = MvPowerSeries.C ((l : L) ^ (E + 2)) * MvPowerSeries.X i := by
    intro i
    have : w978319 R _ hR' (e i) = ⟨algebraMap L K (ev (u i)), hR' _ (w000881 _)⟩ := rfl
    simp only [U, map_sub, w210116, this, w533035 _ _ (w000881 _)]
    ring
  have hε : ∀ Q, τ (MvPolynomial.eval₂Hom (w978319 R _ hR') U Q) =
      (v746314 ((l : L) ^ (E + 2)) (Q.map (w.valuation L).integer.subtype) : MvPowerSeries (Fin g) L) :=
    w516695 R _ hR' U τ w533035 _ w619907
  have w019283 : ∀ Q, (MvPolynomial.eval₂Hom (w978319 R _ hR') U Q : K) =
      MvPolynomial.aeval T (v746314 ((l : L) ^ (E + 2)) (Q.map (w.valuation L).integer.subtype)) :=
    coe_eval₂Hom R _ hR' U _ T hUK
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range fun i => (u i : K))) K :=
    Algebra.IsAlgebraic.of_finite _ _
  have hinj : ∀ r : R, r ≠ 0 → τ r ≠ 0 := fun r hr =>
    w244179 w R hR' hD u e halg τ w065503 hε hr
  let ν := w295431 τ hlv w060693 hG
  have hS : nonZeroDivisors R ≤ ν.supp.primeCompl := by
    intro s hs
    show s ∉ ν.supp
    rw [Valuation.mem_supp_iff]
    intro h0
    exact hinj s (nonZeroDivisors.ne_zero hs) ((w398793 hlv (w060693 s)).v217028.1 h0)
  let w939626 := ν.extendToLocalization hS K
  have w737468 : ∀ r : R, w939626 (r : K) = w138365 (w.valuation L) (τ r) := fun r =>
    ν.extendToLocalization_apply_map_apply hS K r
  have w107972 := w418721 w R τ w939626 w737468 hR' w533035
  have w269974 : ∀ P : MvPolynomial (Fin g) L, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ z : R, (z : K) =
      algebraMap L K ((l : L) ^ k) * MvPolynomial.aeval T P ∧
        τ z = MvPowerSeries.C ((l : L) ^ k) * (P : MvPowerSeries (Fin g) L) := by
    intro P
    obtain ⟨k₀, hk⟩ := w004611 (w.valuation L) hlv w065503 P
    refine ⟨k₀, fun k hk' => ?_⟩
    obtain ⟨Q, hQ⟩ := hk k hk'
    refine ⟨MvPolynomial.eval₂Hom (w978319 R _ hR') U Q, ?_, ?_⟩
    · rw [w019283, hQ, map_mul, MvPolynomial.aeval_C]
    · rw [hε, hQ, MvPolynomial.coe_mul, MvPolynomial.coe_C]
  have w685657 := w488720 w R τ w939626 w737468 T w308160 w107972 w269974
  have hequiv := Valuation.isEquiv_valuation_valuationSubring w939626
  have w873187 : AlgebraicIndependent L T := by
    rw [w971312]
    exact w805293 hu _ w065503
  have hTfin : FiniteDimensional (IntermediateField.adjoin L (Set.range T)) K := by
    rw [w971312, w139587 _ _ w065503]
    exact hfin
  have w214339 : w481207 w T w939626.valuationSubring := by
    intro P
    rw [Valuation.mem_valuationSubring_iff]
    constructor
    · intro h d
      rw [← MvPolynomial.coeff_coe]
      exact ((w685657 P).1 d).trans h
    · intro h
      obtain ⟨α, hα⟩ := (w685657 P).2
      rw [← hα, MvPolynomial.coeff_coe]
      exact h α
  have w289654 : ∀ x : K, ∃ c : L, w939626.valuationSubring.valuation x =
      w939626.valuationSubring.valuation (algebraMap L K c) := by
    intro x
    obtain ⟨c, hc⟩ := w498800 w R τ w939626 w737468 hlv w060693 hinj w107972 x
    exact ⟨c, hequiv.val_eq.1 hc⟩
  have hres : ∀ x ∈ w939626.valuationSubring, ∃ q : Polynomial K, (∀ i, q.coeff i ∈ w939626.valuationSubring ∧
      q.coeff i ∈ IntermediateField.adjoin L (Set.range T)) ∧
      w939626.valuationSubring.valuation (q.eval x) < 1 ∧
        w939626.valuationSubring.valuation (q.derivative.eval x) = 1 := by
    intro x hx
    rw [Valuation.mem_valuationSubring_iff] at hx
    obtain ⟨B, A, b, hb, hB, hA, hlt⟩ :=
      w280025 w R τ w939626 w737468 hlv w060693 hinj w107972 T w685657 w308160 w269974 hx
    have hvb : w.valuation L b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
    have w791419 : algebraMap L K b ≠ 0 := (map_ne_zero _).2 hb
    let β := MvPolynomial.aeval T B / algebraMap L K b
    let α' := MvPolynomial.aeval T A / algebraMap L K b
    have hβ : w939626 β = 1 := by
      simp only [β, map_div₀, hB, w107972]
      exact div_self hvb
    have hα' : w939626 α' ≤ 1 := by
      simp only [α', map_div₀, w107972]
      exact (div_le_one₀ (zero_lt_iff.2 hvb)).2 hA
    have hmem : ∀ P, MvPolynomial.aeval T P / algebraMap L K b ∈ IntermediateField.adjoin L (Set.range T) :=
      fun P => div_mem (w295069 T P) (IntermediateField.algebraMap_mem _ _)
    refine ⟨Polynomial.C β * Polynomial.X - Polynomial.C α', fun i => ?_, ?_, ?_⟩
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [sub_zero]
        exact ⟨(Valuation.mem_valuationSubring_iff _ _).2 hβ.le, hmem B⟩
      · rw [zero_sub]
        exact ⟨neg_mem ((Valuation.mem_valuationSubring_iff _ _).2 hα'), neg_mem (hmem A)⟩
      · rw [sub_zero]
        exact ⟨zero_mem _, zero_mem _⟩
    · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      apply (Valuation.isEquiv_iff_val_lt_one.1 hequiv).1
      have : β * x - α' = (MvPolynomial.aeval T B * x - MvPolynomial.aeval T A) / algebraMap L K b := by
        simp only [β, α']
        ring
      rw [this, map_div₀, w107972]
      exact (div_lt_one₀ (zero_lt_iff.2 hvb)).2 hlt
    · simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul_X, Polynomial.derivative_C, sub_zero,
        Polynomial.eval_C]
      exact (Valuation.isEquiv_iff_val_eq_one.1 hequiv).1 hβ
  obtain ⟨O', -, w003287⟩ := hU L K g w w939626.valuationSubring T w873187 hTfin w214339 w289654 hres
  exact ⟨O', w003287⟩

end w439130.w611278.w681870.w046419
