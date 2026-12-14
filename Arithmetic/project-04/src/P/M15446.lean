module
public import P.M39924
public import P.M62728
public import P.M49128
public import P.M52688
public import P.M55047
public import P.M40770
public import P.M11697
public import P.M97077
public import P.M50173

@[expose] public section

namespace w387988.v622112


open Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Manifold

section Helpers

private lemma w357599 {p : ℕ} (a b : SL(2, ℤ)) :
    (a * b).1.map ((↑) : ℤ → ZMod p) = a.1.map ((↑) : ℤ → ZMod p) * b.1.map ((↑) : ℤ → ZMod p) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma w024607 {p : ℕ} : (1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [Matrix.SpecialLinearGroup.coe_one]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma w065898 {p : ℕ} (a : SL(2, ℤ)) :
    a⁻¹.1.map ((↑) : ℤ → ZMod p) * a.1.map ((↑) : ℤ → ZMod p) = 1 ∧
      a.1.map ((↑) : ℤ → ZMod p) * a⁻¹.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← w357599, ← w357599, inv_mul_cancel, mul_inv_cancel, w024607]
  exact ⟨rfl, rfl⟩

private lemma w197110 {p : ℕ} (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := ((Int.castRingHom (ZMod p)).map_det g.1).symm
  rw [g.2, map_one] at h
  exact h

private lemma w988022 (γ : SL(2, ℤ)) (z : ℍ) :
    γ • z = (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ : SL(2, ℝ)) • z := by
  rw [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
  simp

private lemma w893929 (γ : SL(2, ℤ)) (x y : ℍ) : dist (γ • x) (γ • y) = dist x y := by
  rw [w988022 γ x, w988022 γ y]
  exact dist_smul _ _ _

private lemma w256234 {f : ℍ → ℂ} (hf : MDiff f) (τ : ℍ) :
    AnalyticAt ℂ (fun z => f (ofComplex z)) τ := by
  have hd : DifferentiableOn ℂ (fun z => f (ofComplex z)) {z : ℂ | 0 < z.im} := fun z hz =>
    (mdifferentiableAt_iff.mp (hf ⟨z, hz⟩)).differentiableWithinAt
  exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ.im_pos)

private def w443438 {K : Type*} [Field K] (v : Valuation K ℝ≥0) :
    Subring (MvPolynomial (Fin 2) K) where
  carrier := {Q | ∀ e, v (Q.coeff e) ≤ 1}
  mul_mem' {p q} hp hq e := by
    rw [MvPolynomial.coeff_mul]
    refine v.map_sum_le fun x _ => ?_
    rw [map_mul]
    exact mul_le_one' (hp _) (hq _)
  one_mem' e := by
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  add_mem' {p q} hp hq e := by
    rw [show (p + q).coeff e = p.coeff e + q.coeff e by simp]
    exact (v.map_add _ _).trans (max_le (hp e) (hq e))
  zero_mem' e := by simp
  neg_mem' {p} hp e := by
    rw [MvPolynomial.coeff_neg, Valuation.map_neg]
    exact hp e

private lemma w674188 {K : Type*} [Field K] {v : Valuation K ℝ≥0}
    {Q : MvPolynomial (Fin 2) K} : Q ∈ w443438 v ↔ ∀ e, v (Q.coeff e) ≤ 1 := Iff.rfl

private lemma w208330 {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    (c : K) (hc : v c ≤ 1) (P : MvPolynomial (Fin 2) K) (hP : ∀ e, v (P.coeff e) ≤ 1)
    (e : Fin 2 →₀ ℕ) :
    v ((MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C c) P).coeff e) ≤ 1 := by
  classical
  have hC : ∀ a : K, v a ≤ 1 → MvPolynomial.C a ∈ w443438 v := fun a ha =>
    w674188.2 fun f => by
      rw [MvPolynomial.coeff_C]
      split_ifs
      · exact ha
      · simp
  have hX : ∀ k : Fin 2, MvPolynomial.X k + MvPolynomial.C c ∈ w443438 v := fun k =>
    Subring.add_mem _ (w674188.2 fun f => by
      rw [MvPolynomial.coeff_X]
      split_ifs <;> simp) (hC c hc)
  have hmem : MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C c) P ∈
      w443438 v := by
    rw [MvPolynomial.as_sum P, map_sum]
    refine Subring.sum_mem _ fun m _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    exact Subring.mul_mem _ (hC _ (hP m)) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hX i) _)
  exact w674188.1 hmem e

end Helpers

theorem w457152 {p : ℕ} [Fact p.Prime] (hp : 10 ^ 40 ≤ p) (K : Subfield ℂ)
    (v' : Valuation K ℝ≥0) (hcyc : ∀ x ∈ w012249 p, x ∈ K)
    (w258551 : v' ((6 * p : ℕ) : K) = 1) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R)
    (ψ S : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (hS : S.det = 1)
    (w592256 : (S.adjugate * ψ).trace = 0)
    (τ₀ τ₁ : ℍ) (w095346 : w949631 τ₀ ∈ K) (hj₁ : w949631 τ₁ ∈ K) (h0 : w949631 τ₁ ≠ 0)
    (h1728 : w949631 τ₁ ≠ 1728) (hu : v' ⟨_, w095346⟩ = 1) (hu' : v' (⟨_, w095346⟩ - 1728) = 1)
    (w315680 : ∀ k a, w709496 k p a τ₀ ∈ K) (w665027 : ∀ k a, w709496 k p a τ₁ ∈ K)
    (w159470 : ∀ a, a ≠ 0 → v' (⟨_, w665027 0 (S.mulVec a)⟩ - ⟨_, w315680 0 a⟩) < 1)
    (ε : ℝ≥0) (hε : 0 < ε) (w316566 : ε ≤ 1) (w337904 : v' (⟨_, hj₁⟩ - ⟨_, w095346⟩) ≤ ε)
    (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (w051453 : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (w949631 (ofComplex z) - w949631 τ₁) ^ e * H z)
    (hHK : H τ₁ ∈ K) :
    v' ⟨H τ₁, hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) - e)  := by
  classical
  have hp' : 1000 ≤ p := le_trans (by norm_num) hp
  have w144036 : w341627 := w478533.2.1
  obtain ⟨γ, hγ, s, hcard, hs⟩ := w926706 hp' ψ S hS w592256
  obtain ⟨T₁, hl₁, he₁, hv₁, hu₁⟩ :=
    w086271 hp' K v' hcyc w258551 τ₀ w095346 hu hu' w315680 (N * s.card)
  have w424745 : ∀ δ : SL(2, ℤ), MDiff fun z => T₁ (δ • z) := fun δ => by
    obtain ⟨B, φ, h, -⟩ := he₁ δ
    exact h.1
  set T₂ : ℍ → ℂ := fun z => T₁ (γ⁻¹ • z) with hT₂
  have hl₂ : ∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T₂ (δ • z) = T₂ z := by
    intro δ hδ z
    have h := hl₁ (γ⁻¹ * δ * γ) (by
      rw [w357599, w357599, hδ, mul_one, (w065898 γ).1]) (γ⁻¹ • z)
    simpa [hT₂, mul_smul] using h
  have he₂ : ∀ δ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), w899367 p B (fun z => T₂ (δ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1 := by
    intro δ
    obtain ⟨B, φ, h, hφ⟩ := he₁ (γ⁻¹ * δ)
    refine ⟨B, φ, ?_, hφ⟩
    have e : (fun z => T₂ (δ • z)) = fun z => T₁ ((γ⁻¹ * δ) • z) :=
      funext fun z => by simp [hT₂, mul_smul]
    rw [e]
    exact h
  have hv₂ : ∀ δ : SL(2, ℤ), (∀ δ' : SL(2, ℤ), δ'.1.map ((↑) : ℤ → ZMod p) = 1 →
      δ' • (γ • τ₀) ≠ δ • (γ • τ₀)) → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ →
        dist z (δ • (γ • τ₀)) ≤ ε → ‖T₂ z‖ ≤ C * ε ^ (N * s.card) := by
    intro δ hδ
    obtain ⟨C, r₀, hr₀, hb⟩ := hv₁ (γ⁻¹ * δ * γ) fun δ'' w627052 heq => hδ (γ * δ'' * γ⁻¹)
      (by rw [w357599, w357599, w627052, mul_one, (w065898 γ).2])
      (by rw [mul_smul, mul_smul, inv_smul_smul, heq]; simp [mul_smul])
    refine ⟨C, r₀, hr₀, fun z ε hε hz => hb _ ε hε ?_⟩
    rw [show (γ⁻¹ * δ * γ) • τ₀ = γ⁻¹ • δ • γ • τ₀ by simp [mul_smul], w893929]
    exact hz
  obtain ⟨w764615, w292444⟩ := hu₁ τ₀ fun a _ => ⟨w315680 0 a, w315680 0 a, by simp⟩
  have w451795 : ∀ a, w709496 0 p a (γ⁻¹ • τ₁) = w709496 0 p (S.mulVec a) τ₁ := fun a => by
    rw [← w144036 0 p γ a (γ⁻¹ • τ₁), smul_inv_smul, hγ]
  obtain ⟨w655678, w616197⟩ := hu₁ (γ⁻¹ • τ₁) fun a ha => by
    refine ⟨(w451795 a).symm ▸ w665027 0 (S.mulVec a), w315680 0 a, ?_⟩
    have e : (⟨w709496 0 p a (γ⁻¹ • τ₁), (w451795 a).symm ▸ w665027 0 (S.mulVec a)⟩ : K) =
        ⟨_, w665027 0 (S.mulVec a)⟩ := Subtype.ext (w451795 a)
    rw [e]
    exact w159470 a ha
  have hs' : ∀ X ∈ s, w109447 ψ X ∧ w891620 X τ₀ (γ • τ₀) ∧ -X ∉ s := fun X hX =>
    ⟨(hs X hX).1, (hs X hX).2.2 τ₀, (hs X hX).2.1⟩
  obtain ⟨Q, ιF, _, F, w544475, hQi, w070215, w904136, ⟨k₀, hk₀⟩, w612022⟩ :=
    w114724 hR ψ hψ K hcyc v' s hs' hl₁ hl₂ he₁ he₂ hv₁ hv₂
  have w234513 : w949631 τ₀ ≠ 0 := fun h => by
    have e : (⟨_, w095346⟩ : K) = 0 := Subtype.ext h
    rw [e, map_zero] at hu
    exact zero_ne_one hu
  have w529931 : w949631 τ₀ ≠ 1728 := fun h => by
    have e : (⟨_, w095346⟩ : K) - 1728 = 0 := by
      rw [sub_eq_zero]
      exact Subtype.ext (h.trans (by norm_cast))
    rw [e, map_zero] at hu'
    exact zero_ne_one hu'
  have hint : ∀ i m, v' ((MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (⟨_, w095346⟩ : K)) (Q.coeff i)).coeff m) ≤ 1 := fun i m =>
    w208330 v' _ hu.le (Q.coeff i) (hQi i) m
  have w800715 : ∀ i m, (MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (⟨_, w095346⟩ : K)) (Q.coeff i)).coeff m ≠ 0 →
      (Q.natDegree - i) * (N * s.card) ≤ 1 * m 0 + 1 * m 1 := by
    intro i m hm
    rw [one_mul, one_mul]
    exact w218322 (Q.coeff i) τ₀ (γ • τ₀) (fun _ => ⟨_, w095346⟩) rfl
      (w340991 γ τ₀).symm ⟨w234513, w529931⟩ ⟨by rwa [w340991], by rwa [w340991]⟩ _ (w070215 i) m hm
  have hF : ∀ k, AnalyticAt ℂ (fun z => F k τ₀ (ofComplex z)) τ₁ ∧
      (e : ℕ∞) ≤ analyticOrderAt (fun z => F k τ₀ (ofComplex z)) τ₁ := by
    intro k
    obtain ⟨g, h, hgh⟩ := w612022 k
    obtain ⟨ψ', hψ'⟩ : ∃ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p),
        ψ' = h⁻¹.1.map ((↑) : ℤ → ZMod p) * (ψ * g.1.map ((↑) : ℤ → ZMod p)) := ⟨_, rfl⟩
    have w557112 : ψ'.det = t := by
      rw [hψ', Matrix.det_mul, Matrix.det_mul, w197110, w197110, hψ, one_mul,
        mul_one]
    have hR' : ∀ w : ℍ, R ψ (g • τ₀) (h • w) = R ψ' τ₀ w := fun w => by
      rw [(hR.w635701 ψ g 1 τ₀ (h • w) hψ).2, ← (hR.w635701 ψ' 1 h τ₀ w w557112).1, hψ',
        ← mul_assoc, (w065898 h).2, one_mul]
    have w990265 : (fun z => F k τ₀ (ofComplex z)) = (fun z => R ψ' τ₀ (ofComplex z)) *
        fun z => T₁ (g • τ₀) * T₁ ((γ⁻¹ * h) • ofComplex z) := by
      funext z
      simp only [Pi.mul_apply, hgh, hR', hT₂, mul_smul]
      ring
    obtain ⟨ha, w472461⟩ := hle ψ' w557112
    have hb : AnalyticAt ℂ (fun z => T₁ (g • τ₀) * T₁ ((γ⁻¹ * h) • ofComplex z)) τ₁ :=
      analyticAt_const.mul
        (w256234 (f := fun w => T₁ ((γ⁻¹ * h) • w)) (w424745 _) τ₁)
    rw [w990265]
    refine ⟨ha.mul hb, ?_⟩
    rw [analyticOrderAt_mul ha hb]
    exact w472461.trans le_self_add
  have w026028 : ContinuousAt (fun z : ℂ => T₂ (ofComplex z)) τ₁ :=
    (w256234 (w424745 γ⁻¹) τ₁).continuousAt
  have w139726 : T₂ (ofComplex (τ₁ : ℂ)) = T₁ (γ⁻¹ • τ₁) := by simp [hT₂, ofComplex_apply]
  set H' : ℂ → ℂ := fun z => H z * T₁ τ₀ * T₂ (ofComplex z) with w837062
  have w099749 : ContinuousAt H' τ₁ := (hH.mul continuousAt_const).mul w026028
  have w565904 : ∀ᶠ z in nhds (τ₁ : ℂ),
      F k₀ τ₀ (ofComplex z) = (w949631 (ofComplex z) - w949631 τ₁) ^ e * H' z :=
    w051453.mono fun z hz => by
      simp only [w837062]
      rw [hk₀, hz]
      ring
  have w006917 : H' τ₁ ∈ K := by
    simp only [w837062, w139726]
    exact mul_mem (mul_mem hHK w764615) w655678
  obtain ⟨w157548, w432456⟩ := w673997 Q w544475 F w904136 τ₀ τ₁ ⟨_, w095346⟩ ⟨_, hj₁⟩
    rfl rfl h0 h1728 e hF
  have w169087 := w410379 v' Q w544475 ⟨_, w095346⟩ ⟨_, w095346⟩ ⟨_, hj₁⟩ 1
    e (N * s.card) one_pos ε hε w316566 (by rw [sub_self, map_zero]; exact zero_le) w337904 hint w800715
    w157548 _ (w432456 k₀ H' w099749 w565904 w006917)
  have hyv : (⟨H' τ₁, w006917⟩ : K) = ⟨H τ₁, hHK⟩ * ⟨_, w764615⟩ * ⟨_, w655678⟩ :=
    Subtype.ext (by
      change H' τ₁ = H τ₁ * T₁ τ₀ * T₁ (γ⁻¹ • τ₁)
      simp only [w837062, w139726])
  rw [hyv, map_mul, map_mul, w292444, w616197, mul_one, mul_one] at w169087
  refine w169087.trans (le_of_eq ?_)
  rw [hcard]
  push_cast
  ring_nf

end w387988.v622112
