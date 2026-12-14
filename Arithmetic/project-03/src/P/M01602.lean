module
public import P.M82309

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w046419
open NumberField IsDedekindDomain
open scoped WithZero nonZeroDivisors

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} (w : HeightOneSpectrum (𝓞 L))
  (R : Subring K) (τ : R →+* MvPowerSeries (Fin g) L) (w939626 : Valuation K ℤᵐ⁰)
  (w737468 : ∀ r : R, w939626 (r : K) = w138365 (w.valuation L) (τ r))

include w737468 in
theorem w418721 (hR : ∀ c : L, w.valuation L c ≤ 1 → algebraMap L K c ∈ R)
    (w533035 : ∀ (c : L) (h : algebraMap L K c ∈ R), w.valuation L c ≤ 1 → τ ⟨_, h⟩ = MvPowerSeries.C c) (c : L) :
    w939626 (algebraMap L K c) = w.valuation L c := by
  have hint : ∀ c, w.valuation L c ≤ 1 → w939626 (algebraMap L K c) = w.valuation L c := by
    intro c hc
    have h1 : w805693 (w.valuation L) (MvPowerSeries.C c : MvPowerSeries (Fin g) L) (w.valuation L c) := by
      simpa using w778313 (w026625 (v := w.valuation L) (g := g)) c
    have := w737468 ⟨_, hR c hc⟩
    rw [w533035 c _ hc, h1.w483090] at this
    exact this
  by_cases hc : w.valuation L c ≤ 1
  · exact hint c hc
  · have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    have hinv : w.valuation L c⁻¹ ≤ 1 := ((Valuation.one_lt_val_iff _ hc0).1 (lt_of_not_ge hc)).le
    have := hint c⁻¹ hinv
    rw [map_inv₀, map_inv₀, map_inv₀] at this
    exact inv_injective this

variable {q : ℤᵐ⁰} (hq : q < 1) (w060693 : ∀ r, w155511 (w.valuation L) q (τ r))

include w737468 hq w060693 in
theorem w498800 [IsFractionRing R K] (hinj : ∀ r : R, r ≠ 0 → τ r ≠ 0)
    (w107972 : ∀ c : L, w939626 (algebraMap L K c) = w.valuation L c) (x : K) :
    ∃ c : L, w939626 x = w939626 (algebraMap L K c) := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  obtain ⟨α, hα⟩ := (w398793 hq (w060693 r)).2
  have hG := w398793 hq (w060693 s)
  obtain ⟨β, hβ⟩ := hG.2
  refine ⟨MvPowerSeries.coeff α (τ r) / MvPowerSeries.coeff β (τ s), ?_⟩
  rw [map_div₀ (algebraMap L K), map_div₀ w939626, map_div₀ w939626, w107972, w107972, hα, hβ]
  exact congrArg₂ (· / ·) (w737468 r) (w737468 s)

def v423373 (N : ℕ) (H : MvPowerSeries (Fin g) L) : MvPolynomial (Fin g) L :=
  ∑ α ∈ (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N)).filter (fun α => α.degree < N),
    MvPolynomial.monomial α (MvPowerSeries.coeff α H)

omit [NumberField L] in
theorem v628566 (N : ℕ) (H : MvPowerSeries (Fin g) L) (α : Fin g →₀ ℕ) :
    (v423373 N H).coeff α = if α.degree < N then MvPowerSeries.coeff α H else 0 := by
  classical
  simp only [v423373, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hd : α.degree < N
  · have hmem : α ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N) := by
      rw [Finset.mem_Iic, Finsupp.le_def]
      intro j
      have : α j ≤ α.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simpa using (this.trans hd.le)
    simp [hd, hmem]
  · simp [hd]

include w737468 in
theorem w488720 (T : Fin g → K) {π : L} (hπ : π ≠ 0)
    (w107972 : ∀ c : L, w939626 (algebraMap L K c) = w.valuation L c)
    (hS : ∀ P : MvPolynomial (Fin g) L, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ z : R, (z : K) = algebraMap L K (π ^ k) *
      MvPolynomial.aeval T P ∧ τ z = MvPowerSeries.C (π ^ k) * (P : MvPowerSeries (Fin g) L))
    (P : MvPolynomial (Fin g) L) :
    w805693 (w.valuation L) (P : MvPowerSeries (Fin g) L) (w939626 (MvPolynomial.aeval T P)) := by
  obtain ⟨k₀, hk⟩ := hS P
  obtain ⟨z, w769612, w007372⟩ := hk k₀ le_rfl
  obtain ⟨a, ha⟩ := w836656 (w.valuation L) P
  have h := w737468 z
  rw [w769612, w007372, (w778313 ha _).w483090, map_mul, w107972] at h
  have w713276 : w.valuation L (π ^ k₀) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hπ)
  rwa [mul_left_cancel₀ w713276 h]

include w737468 hq w060693 in
theorem w280025 [IsFractionRing R K] (hinj : ∀ r : R, r ≠ 0 → τ r ≠ 0)
    (w107972 : ∀ c : L, w939626 (algebraMap L K c) = w.valuation L c) (T : Fin g → K)
    (w685657 : ∀ P : MvPolynomial (Fin g) L,
      w805693 (w.valuation L) (P : MvPowerSeries (Fin g) L) (w939626 (MvPolynomial.aeval T P)))
    {π : L} (hπ : π ≠ 0)
    (hS : ∀ P : MvPolynomial (Fin g) L, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ z : R, (z : K) = algebraMap L K (π ^ k) *
      MvPolynomial.aeval T P ∧ τ z = MvPowerSeries.C (π ^ k) * (P : MvPowerSeries (Fin g) L))
    {x : K} (hx : w939626 x ≤ 1) :
    ∃ (B A : MvPolynomial (Fin g) L) (b : L), b ≠ 0 ∧ w939626 (MvPolynomial.aeval T B) = w.valuation L b ∧
      w939626 (MvPolynomial.aeval T A) ≤ w.valuation L b ∧
      w939626 (MvPolynomial.aeval T B * x - MvPolynomial.aeval T A) < w.valuation L b := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [show algebraMap R K r = (r : K) from rfl, show algebraMap R K s = (s : K) from rfl] at hx ⊢
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hsK : (s : K) ≠ 0 := by simpa using hs0
  have hF := w398793 hq (w060693 r)
  have hG := w398793 hq (w060693 s)
  have hbv : w138365 (w.valuation L) (τ s) ≠ 0 := fun h => hinj s hs0 (hG.v217028.1 h)
  obtain ⟨α₀, hα₀⟩ := hG.2
  have w055743 : MvPowerSeries.coeff α₀ (τ s) ≠ 0 := by
    intro h
    apply hbv
    rw [← hα₀, h, map_zero]
  have hrs : w138365 (w.valuation L) (τ r) ≤ w138365 (w.valuation L) (τ s) := by
    rw [map_div₀, w737468 r, w737468 s] at hx
    exact (div_le_one₀ (zero_lt_iff.2 hbv)).1 hx
  obtain ⟨N, hN⟩ := exists_pow_lt₀ hq (Units.mk0 _ hbv)
  simp only [Units.val_mk0] at hN
  set bv := w138365 (w.valuation L) (τ s)
  have w740289 : ∀ H : MvPowerSeries (Fin g) L, w155511 (w.valuation L) q H → ∀ α,
      w.valuation L (MvPowerSeries.coeff α (H - (v423373 N H : MvPowerSeries (Fin g) L))) < bv := by
    intro H hH α
    rw [map_sub, MvPolynomial.coeff_coe, v628566]
    split_ifs with hd
    · rw [sub_self, map_zero]
      exact zero_lt_iff.2 hbv
    · rw [sub_zero]
      exact (hH α).trans_lt ((pow_le_pow_right_of_le_one' hq.le (not_lt.1 hd)).trans_lt hN)
  have hle : ∀ (H : MvPowerSeries (Fin g) L) (a : ℤᵐ⁰), w805693 (w.valuation L) H a → a ≤ bv → ∀ α,
      w.valuation L (MvPowerSeries.coeff α (v423373 N H : MvPowerSeries (Fin g) L)) ≤ bv := by
    intro H a ha hab α
    rw [MvPolynomial.coeff_coe, v628566]
    split_ifs
    · exact (ha.1 α).trans hab
    · rw [map_zero]
      exact zero_le'
  have w896707 := hle (τ s) bv hG le_rfl
  have w010422 := hle (τ r) _ hF hrs
  have w842606 : α₀.degree < N := by
    by_contra h
    have := (w060693 s α₀).trans (pow_le_pow_right_of_le_one' hq.le (not_lt.1 h))
    rw [hα₀] at this
    exact absurd hN (not_lt.2 this)
  have hBmax : w805693 (w.valuation L) (v423373 N (τ s) : MvPowerSeries (Fin g) L) bv :=
    ⟨w896707, α₀, by rw [MvPolynomial.coeff_coe, v628566, if_pos w842606, hα₀]⟩
  have w623360 : w939626 (MvPolynomial.aeval T (v423373 N (τ s))) = bv := (w685657 _).v633342 hBmax
  have w252994 : w939626 (MvPolynomial.aeval T (v423373 N (τ r))) ≤ bv := by
    obtain ⟨α, hα⟩ := (w685657 (v423373 N (τ r))).2
    rw [← hα]
    exact w010422 α
  refine ⟨v423373 N (τ s), v423373 N (τ r), _, w055743, w623360.trans hα₀.symm, hα₀.symm ▸ w252994, ?_⟩
  rw [hα₀]
  obtain ⟨w044747, w892758⟩ := hS (v423373 N (τ s))
  obtain ⟨w500368, w976842⟩ := hS (v423373 N (τ r))
  obtain ⟨w332852, w313968, w586944⟩ := w892758 (max w044747 w500368) (le_max_left _ _)
  obtain ⟨w470140, w414435, w483464⟩ := w976842 (max w044747 w500368) (le_max_right _ _)
  have hm0 : w.valuation L (π ^ max w044747 w500368) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hπ)
  have w157548 : (s : K) * ((r : K) / s) = r := by field_simp
  have w485425 : ((w332852 * r - w470140 * s : R) : K) = algebraMap L K (π ^ max w044747 w500368) * (s : K) *
      (MvPolynomial.aeval T (v423373 N (τ s)) * ((r : K) / s) - MvPolynomial.aeval T (v423373 N (τ r))) := by
    push_cast
    rw [w313968, w414435]
    simp only [map_pow]
    linear_combination (-(algebraMap L K π ^ max w044747 w500368 * MvPolynomial.aeval T (v423373 N (τ s)))) * w157548
  have w188092 : τ (w332852 * r - w470140 * s) = MvPowerSeries.C (π ^ max w044747 w500368) *
      ((v423373 N (τ s) : MvPowerSeries (Fin g) L) * τ r - (v423373 N (τ r) : MvPowerSeries (Fin g) L) * τ s) := by
    rw [map_sub, map_mul, map_mul, w586944, w483464]
    ring
  have w917417 : bv * bv ≠ 0 := mul_ne_zero hbv hbv
  have w713222 : w939626 ((w332852 * r - w470140 * s : R) : K) < w.valuation L (π ^ max w044747 w500368) * (bv * bv) := by
    obtain ⟨γ, hγ⟩ := (w398793 hq (w060693 (w332852 * r - w470140 * s))).2
    rw [w737468, ← hγ, w188092, MvPowerSeries.coeff_C_mul, map_mul]
    refine mul_lt_mul_of_pos_left ?_ (zero_lt_iff.2 hm0)
    have w759487 : (v423373 N (τ s) : MvPowerSeries (Fin g) L) * τ r -
        (v423373 N (τ r) : MvPowerSeries (Fin g) L) * τ s =
        (v423373 N (τ s) : MvPowerSeries (Fin g) L) * (τ r - v423373 N (τ r)) -
          (v423373 N (τ r) : MvPowerSeries (Fin g) L) * (τ s - v423373 N (τ s)) := by ring
    rw [w759487, map_sub]
    refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
    · rw [MvPowerSeries.coeff_mul]
      refine Valuation.map_sum_lt _ w917417 fun p _ => ?_
      rw [map_mul]
      exact (mul_le_mul' (w896707 p.1) le_rfl).trans_lt
        (mul_lt_mul_of_pos_left (w740289 _ (w060693 r) p.2) (zero_lt_iff.2 hbv))
    · rw [MvPowerSeries.coeff_mul]
      refine Valuation.map_sum_lt _ w917417 fun p _ => ?_
      rw [map_mul]
      exact (mul_le_mul' (w010422 p.1) le_rfl).trans_lt
        (mul_lt_mul_of_pos_left (w740289 _ (w060693 s) p.2) (zero_lt_iff.2 hbv))
  rw [w485425, map_mul, map_mul, w107972, w737468 s] at w713222
  by_contra w112245
  push_neg at w112245
  have := mul_le_mul' (le_refl (w.valuation L (π ^ max w044747 w500368) * bv)) w112245
  exact absurd w713222 (not_lt.2 (by rw [← mul_assoc]; exact this))

end w439130.w611278.w681870.w046419
