module
public import P.M33885

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private lemma w239710 {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (R : MvPolynomial (w935068 g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c w => ε c * w304546 M τ w (σ c)) R z = w029429 s τ σ ε R z := by
  induction R using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C]; simp [w029429]
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq]; simp [w029429, eval₂_add]
  | mul_X p c hp =>
    rw [map_mul, Pi.mul_apply, hp, eval₂Hom_X']
    simp [w029429, eval₂_mul]

private lemma w537326 {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (R : MvPolynomial (w935068 g M) L) :
    R ∈ w669031 L s τ M σ ε ↔ ∀ z, w029429 s τ σ ε R z = 0 := by
  rw [w669031, RingHom.mem_ker, funext_iff]
  simp only [w239710, Pi.zero_apply]

private lemma w877728 (hAn : w944295) {L : Type} [Field L]
    (s : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ)
    (R : MvPolynomial (w935068 g M) L) :
    AnalyticOnNhd ℂ (w029429 s τ σ ε R) Set.univ := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    have h : w029429 s τ σ ε (C a) = fun _ => s a := by
      funext z; simp [w029429]
    rw [h]; exact analyticOnNhd_const
  | add p q hp hq =>
    have h : w029429 s τ σ ε (p + q) =
        fun z => w029429 s τ σ ε p z + w029429 s τ σ ε q z := by
      funext z; simp [w029429, eval₂_add]
    rw [h]; exact hp.add hq
  | mul_X p c hp =>
    have h : w029429 s τ σ ε (p * X c) =
        fun z => w029429 s τ σ ε p z * (ε c * w304546 M τ z (σ c)) := by
      funext z; simp [w029429, eval₂_mul]
    rw [h]; exact hp.mul (analyticOnNhd_const.mul (hAn g M τ hτ (σ c)))

theorem w999096 : w127723 := by
  intro hAn w025539 g M L _ F _ _ ρ s τ' σ ε hτ' _ w441061 P Q hQ
  set v := w029429 s τ' σ ε with w573381
  have hae : ∀ R, ρ R ≠ 0 → ∀ᵐ z, v R z ≠ 0 := by
    intro R hR
    have w713276 : ∃ z, v R z ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      apply hR
      rw [← RingHom.mem_ker, w441061, w537326]
      exact h
    have w532567 := w025539 g (v R) (w877728 hAn s hτ' σ ε R) w713276
    rw [ae_iff]
    simpa only [not_not] using w532567
  have hex : ∃ PQ : MvPolynomial (w935068 g M) L × MvPolynomial (w935068 g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ P / ρ Q = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, rfl⟩
  obtain ⟨w686030, hPQ⟩ := hex.choose_spec
  set P₀ := hex.choose.1
  set Q₀ := hex.choose.2
  have w688553 : w692027 s τ' σ ε ρ (ρ P / ρ Q) = fun z => v P₀ z / v Q₀ z := by
    funext z
    simp only [w692027, hex, ↓reduceDIte]
    rfl
  have w168253 : ∀ z, v P z * v Q₀ z = v P₀ z * v Q z := by
    have hmem : P * Q₀ - P₀ * Q ∈ w669031 L s τ' M σ ε := by
      rw [← w441061, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
      exact (div_eq_div_iff hQ w686030).mp hPQ
    intro z
    have h := (w537326 s τ' σ ε _).mp hmem z
    simp only [w573381, w029429, eval₂_sub, eval₂_mul] at h ⊢
    exact sub_eq_zero.mp h
  have hcont : ∀ R, Continuous (v R) := fun R =>
    continuousOn_univ.mp (w877728 hAn s hτ' σ ε R).continuousOn
  set U : Set (Fin g → ℂ) := {z | v Q z ≠ 0 ∧ v Q₀ z ≠ 0} with w119769
  have hUopen : IsOpen U :=
    (isOpen_ne_fun (hcont Q) continuous_const).inter (isOpen_ne_fun (hcont Q₀) continuous_const)
  have w833048 : ∀ᵐ z, z ∈ U := (hae Q hQ).and (hae Q₀ w686030)
  have hon : ∀ z ∈ U, w692027 s τ' σ ε ρ (ρ P / ρ Q) z = v P z / v Q z := by
    intro z hz
    rw [w688553]
    exact (div_eq_div_iff hz.2 hz.1).mpr (w168253 z).symm
  refine ⟨hae Q hQ, ?_, ?_⟩
  · filter_upwards [w833048] with z hz
    exact hon z hz
  · filter_upwards [w833048] with z hz
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hUopen.mem_nhds hz] with w hw
    exact hon w hw

end w439130.w611278
