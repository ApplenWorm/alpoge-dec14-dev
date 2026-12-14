module
public import P.M38986

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private theorem w761253 {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (P : MvPolynomial (w935068 g M) L) (z : Fin g → ℂ) :
    w029429 s τ σ ε P z =
      MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c z => ε c * w304546 M τ z (σ c)) P z := by
  have h := MvPolynomial.comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    (fun c z => ε c * w304546 M τ z (σ c)) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
  exact (congrArg (fun φ : MvPolynomial (w935068 g M) L →+* ℂ => φ P) h).symm

private theorem w965724 (hAn : w944295) {L : Type} [Field L]
    (s : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ)
    (P : MvPolynomial (w935068 g M) L) :
    AnalyticOnNhd ℂ (w029429 s τ σ ε P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : w029429 s τ σ ε (C a) = fun _ => s a := by
      funext z; simp [w029429]
    rw [h]; exact analyticOnNhd_const
  | add p q hp hq =>
    have h : w029429 s τ σ ε (p + q) =
        fun z => w029429 s τ σ ε p z + w029429 s τ σ ε q z := by
      funext z; simp [w029429]
    rw [h]; exact hp.add hq
  | mul_X p c hp =>
    have h : w029429 s τ σ ε (p * X c) =
        fun z => w029429 s τ σ ε p z * (ε c * w304546 M τ z (σ c)) := by
      funext z; simp [w029429]
    rw [h]; exact hp.mul (analyticOnNhd_const.mul (hAn g M τ hτ (σ c)))

private theorem w378098 {L : Type} [Field L] {F : Type} [Field F]
    [Algebra L F] {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {σ : w935068 g M ≃ w935068 g M}
    {ε : w935068 g M → ℂ} (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    {P Q : MvPolynomial (w935068 g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    w029429 s τ σ ε P z = w029429 s τ σ ε Q z := by
  have hmem : P - Q ∈ w669031 L s τ M σ ε := by
    rw [← w441061, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact h
  have h0 := congrFun (show MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    (fun c z => ε c * w304546 M τ z (σ c)) (P - Q) = 0 from hmem) z
  rw [w761253, w761253, ← sub_eq_zero]
  simpa only [map_sub, Pi.sub_apply, Pi.zero_apply] using h0

private theorem w748866 (hAn : w944295) (w025539 : w521579)
    {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) {σ : w935068 g M ≃ w935068 g M}
    {ε : w935068 g M → ℂ} (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    {Q : MvPolynomial (w935068 g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, w029429 s τ σ ε Q z ≠ 0 := by
  have hz : ∃ z, w029429 s τ σ ε Q z ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply hQ
    have hmem : Q ∈ w669031 L s τ M σ ε := by
      show MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c z => ε c * w304546 M τ z (σ c)) Q = 0
      funext z
      rw [← w761253]
      exact hcon z
    rw [← w441061, RingHom.mem_ker] at hmem
    exact hmem
  have w532567 := w025539 g _ (w965724 hAn s hτ σ ε Q) hz
  exact ae_iff.2 (by simpa only [ne_eq, not_not] using w532567)

private theorem w819843 (hAn : w944295) (w025539 : w521579)
    {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (s : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε) :
    ∀ᵐ z, w692027 s τ σ ε ρ (1 : F) z = 1 := by
  have hex : ∃ PQ : MvPolynomial (w935068 g M) L × MvPolynomial (w935068 g M) L,
      ρ PQ.2 ≠ 0 ∧ (1 : F) = ρ PQ.1 / ρ PQ.2 := ⟨(1, 1), by simp⟩
  obtain ⟨hQ, hPQ⟩ := hex.choose_spec
  have hPQ' : ρ hex.choose.1 = ρ hex.choose.2 := by
    rw [eq_div_iff hQ, one_mul] at hPQ
    exact hPQ.symm
  filter_upwards [w748866 hAn w025539 hτ w441061 hQ] with z hz
  rw [w692027, dite_eq_left_of_eq_true (eq_true hex),
    w378098 w441061 hPQ' z, div_self hz]

theorem w443129 : w259669 := by
  intro hAn w025539 g M hM hRI hAlg τ hτ L _ _ i y hy hζ w799057 F _ _ ρ hcone s τ' σ ε hτ' hε w441061 k hk
  obtain ⟨c, hc⟩ := hk
  have h1 := w819843 hAn w025539 ρ s hτ' σ ε w441061
  obtain ⟨e, he, w713276, hsum⟩ := hRI τ hτ L i y hy w799057 F ρ hcone s τ' σ ε hτ' hε w441061 2 ![k, 1]
    ![1, -c] (by intro h; simpa using congrFun h 0)
    (by filter_upwards [hc, h1] with z hz w200873; simp [Fin.sum_univ_two, hz, w200873])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hsum
  have he0 : e 0 ≠ 0 := by
    intro h0
    have w860464 : e 1 = 0 := by simpa [h0] using hsum
    exact w713276 (funext (Fin.forall_fin_two.2 ⟨h0, w860464⟩))
  have w649193 : k = -(e 1) / e 0 := by
    rw [eq_div_iff he0]
    linear_combination hsum
  have halg : IsAlgebraic L k := by
    rw [w649193, div_eq_mul_inv]
    exact isAlgebraic_iff_isIntegral.2 ((isAlgebraic_iff_isIntegral.1 (he 1)).neg.mul
      (isAlgebraic_iff_isIntegral.1 (he 0).inv))
  exact hAlg τ hτ L i y hy w799057 hζ F ρ hcone k halg

end w439130.w611278
