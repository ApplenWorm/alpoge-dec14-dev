module
public import P.M01925

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory Filter Topology

variable {g M : ℕ}

private lemma w800348 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (w935068 g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => w304546 M τ z c) P z =
      MvPolynomial.eval₂ i (fun c => w304546 M τ z c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Pi.add_apply, eval₂_add] at *; rw [hp, hq]
  | mul_X p c hp => simp only [map_mul, Pi.mul_apply, eval₂_mul, eval₂_X] at *; rw [hp]; simp

private lemma w243833 {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
    {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F} (hρ : w099430 L i τ M F ρ)
    (P : MvPolynomial (w935068 g M) L) :
    ρ P = 0 ↔ ∀ z, MvPolynomial.eval₂ i (fun c => w304546 M τ z c) P = 0 := by
  rw [← RingHom.mem_ker, hρ, w798904, RingHom.mem_ker, funext_iff]
  simp only [w800348, Pi.zero_apply]

private lemma w870780 (hAn : w944295) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) {L : Type} [Field L] (i : L →+* ℂ) (P : MvPolynomial (w935068 g M) L) :
    Continuous fun z => MvPolynomial.eval₂ i (fun c => w304546 M τ z c) P := by
  have h : (fun z => MvPolynomial.eval₂ i (fun c => w304546 M τ z c) P) =
      fun z => MvPolynomial.eval (fun c => w304546 M τ z c) (MvPolynomial.map i P) := by
    funext z
    rw [MvPolynomial.eval_map]
  rw [h]
  exact (MvPolynomial.continuous_eval _).comp
    (continuous_pi fun c => continuousOn_univ.mp (hAn g M τ hτ c).continuousOn)

private lemma w426995 (hAn : w944295) (w115381 : w590119)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) {L : Type} [Field L] (i : L →+* ℂ)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F)
    (hρ : w099430 L i τ M F ρ) (P₀ Q₀ : MvPolynomial (w935068 g M) L) :
    ∀ᵐ z, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ (ρ P₀ / ρ Q₀) =ᶠ[𝓝 z]
      fun w => MvPolynomial.eval₂ i (fun c => w304546 M τ w c) P₀ /
        MvPolynomial.eval₂ i (fun c => w304546 M τ w c) Q₀ := by
  have w107972 : ∀ P w, w029429 i τ (Equiv.refl _) (fun _ => (1 : ℂ)) P w =
      MvPolynomial.eval₂ i (fun c => w304546 M τ w c) P := by
    intro P w
    simp [w029429]
  by_cases w686030 : ρ Q₀ = 0
  · have h0 := (w243833 hρ Q₀).1 w686030
    refine Eventually.of_forall fun z => Eventually.of_forall fun w => ?_
    beta_reduce
    rw [w686030, div_zero, h0 w, div_zero]
    unfold w692027
    split_ifs with h
    · obtain ⟨hQ, hk⟩ := h.choose_spec
      have hP : ρ h.choose.1 = 0 := (div_eq_zero_iff.mp hk.symm).resolve_right hQ
      rw [w107972, w107972, (w243833 hρ _).1 hP w, zero_div]
    · rfl
  · have hrep : ∃ PQ : MvPolynomial (w935068 g M) L × MvPolynomial (w935068 g M) L,
        ρ PQ.2 ≠ 0 ∧ ρ P₀ / ρ Q₀ = ρ PQ.1 / ρ PQ.2 := ⟨(P₀, Q₀), w686030, rfl⟩
    obtain ⟨hQ, hk⟩ := hrep.choose_spec
    have w168253 : ρ (P₀ * hrep.choose.2 - hrep.choose.1 * Q₀) = 0 := by
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      exact (div_eq_div_iff w686030 hQ).mp hk
    have hcz := (w243833 hρ _).1 w168253
    have hnot : ∀ Q, ρ Q ≠ 0 → Q ∉ w798904 L i τ M := by
      intro Q hQ' hmem
      rw [← hρ, RingHom.mem_ker] at hmem
      exact hQ' hmem
    filter_upwards [w115381 g M τ hτ L i _ (hnot _ hQ), w115381 g M τ hτ L i _ (hnot _ w686030)]
      with z hz hz₀
    filter_upwards [(w870780 hAn hτ i _).continuousAt.eventually_ne hz,
      (w870780 hAn hτ i _).continuousAt.eventually_ne hz₀] with w hw hw₀
    have e := hcz w
    simp only [eval₂_sub, eval₂_mul] at e
    unfold w692027
    simp only [hrep, ↓reduceDIte, w107972]
    rw [div_eq_div_iff hw hw₀]
    linear_combination -e

private lemma w645495 {L : Type} [Field L] (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F)
    (m : w219925 L (w508860 hM ρ) g) (hg : 0 < g) :
    ρ (X (w450659 hM)) ≠ 0 := by
  intro h0
  have hbot : w508860 hM ρ = ⊥ := by
    rw [w508860, IntermediateField.adjoin_eq_bot_iff]
    rintro _ ⟨c, rfl⟩
    have w918091 : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : w935068 g M)) = 0 := h0
    simp only [w918091, div_zero]
    exact zero_mem _
  have hmem : ((m.coord ⟨0, hg⟩ : w508860 hM ρ) : F) ∈ (⊥ : IntermediateField L F) :=
    hbot ▸ (m.coord ⟨0, hg⟩ : w508860 hM ρ).2
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hmem
  have hxa : (m.coord ⟨0, hg⟩ : w508860 hM ρ) =
      algebraMap L (w508860 hM ρ) a := Subtype.ext ha.symm
  apply m.isTranscendenceBasis.1.transcendental ⟨0, hg⟩
  show IsAlgebraic L ((m.coord ⟨0, hg⟩ : w508860 hM ρ))
  rw [hxa]
  exact isAlgebraic_algebraMap a

private lemma w073738 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F)
    (hd : ρ (X (w450659 hM)) ≠ 0) (c b : w935068 g M) :
    ((w944897 hM ρ c / w944897 hM ρ b : w508860 hM ρ) : F) =
      ρ (X c) / ρ (X b) := by
  rw [IntermediateField.coe_div]
  simp only [w944897, w944897]
  exact div_div_div_cancel_right₀ hd _ _

private lemma w190825 (hAn : w944295) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) (b : w935068 g M) (I : Fin g → w935068 g M) :
    AnalyticOnNhd ℂ (fun z => (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun z => w304546 M τ z (I j) / w304546 M τ z b) z
        (Pi.single k 1)).det) {z | w304546 M τ z b ≠ 0} := by
  intro z hz
  have w023342 : ∀ j k : Fin g, AnalyticAt ℂ (fun z =>
      fderiv ℂ (fun z => w304546 M τ z (I j) / w304546 M τ z b) z
        (Pi.single k 1)) z := by
    intro j k
    have hf : AnalyticOnNhd ℂ (fun z => w304546 M τ z (I j) / w304546 M τ z b)
        {z | w304546 M τ z b ≠ 0} :=
      ((hAn g M τ hτ (I j)).mono (Set.subset_univ _)).div
        ((hAn g M τ hτ b).mono (Set.subset_univ _)) fun _ h => h
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single k (1 : ℂ))).analyticAt _).comp
      (hf.fderiv z hz)
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => w023342 (σ j) j)

public theorem w217772 : w280485 := by
  intro hAn w115381 w511750 w553999 w064394 g
  obtain ⟨M₁, hM₁, hD⟩ := w553999 g
  obtain ⟨M₂, hM₂, hR⟩ := w064394 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm
  obtain ⟨c, hc, w042955⟩ :=
    hD M hM (dvd_trans (dvd_mul_right _ _) hdvd) τ hτ L i y hy F ρ hρ m hm
  refine ⟨c, hc, fun b I => ?_⟩
  obtain ⟨J, w148553, w635618⟩ := w511750 g M hM τ hτ L i F ρ hρ m
    (fun j => w944897 hM ρ (I j) / w944897 hM ρ b)
  have w557112 : ∀ᵐ z, (Matrix.of fun j k : Fin g =>
      fderiv ℂ (w692027 i τ (Equiv.refl _) (fun _ => 1) ρ
        (((w944897 hM ρ (I j) / w944897 hM ρ b : w508860 hM ρ)) : F))
        z (Pi.single k 1)).det =
      (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun z => w304546 M τ z (I j) / w304546 M τ z b) z
          (Pi.single k 1)).det := by
    rcases Nat.eq_zero_or_pos g with hg | hg
    · subst hg
      exact Eventually.of_forall fun z => by simp [Matrix.det_isEmpty]
    have hd := w645495 hM ρ m hg
    have w264725 : ∀ᵐ z, ∀ j, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ
        (((w944897 hM ρ (I j) / w944897 hM ρ b : w508860 hM ρ)) : F)
          =ᶠ[𝓝 z] fun z => w304546 M τ z (I j) / w304546 M τ z b := by
      rw [ae_all_iff]
      intro j
      rw [w073738 hM ρ hd]
      simpa using w426995 hAn w115381 hτ i ρ hρ (X (I j)) (X b)
    filter_upwards [w264725] with z hz
    congr 1
    ext j k
    simp only [Matrix.of_apply]
    rw [(hz j).fderiv_eq]
  have key : ∀ᵐ z, c * w692027 i τ (Equiv.refl _) (fun _ => 1) ρ
      (((J : w508860 hM ρ)) : F) z =
      (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun z => w304546 M τ z (I j) / w304546 M τ z b) z
          (Pi.single k 1)).det := by
    filter_upwards [w042955, w635618, w557112] with z h1 h2 h3
    rw [← h3, ← h2, h1, mul_comm]
  refine ⟨J, hR M hM (dvd_trans (dvd_mul_left _ _) hdvd) τ hτ L i y hy F ρ hρ b J
    ⟨fun z => (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun z => w304546 M τ z (I j) / w304546 M τ z b) z
          (Pi.single k 1)).det / c,
      fun z hz => (w190825 hAn hτ b I z hz).div_const, ?_⟩, w148553, key⟩
  filter_upwards [key] with z hz
  rw [← hz, mul_div_cancel_left₀ _ hc]

end w439130.w611278
