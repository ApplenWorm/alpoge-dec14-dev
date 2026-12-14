module
public import P.M46089

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory Filter Topology

variable {g M : ℕ}

private lemma w116631 {L : Type} [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (w935068 g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => w304546 M τ z c) P z =
      MvPolynomial.eval₂ i (fun c => w304546 M τ z c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq, eval₂_add]
  | mul_X p c hp => rw [map_mul, Pi.mul_apply, hp, eval₂Hom_X', eval₂_mul, eval₂_X]

private lemma w969470 (hAn : w944295) {L : Type} [Field L] (i : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (P : MvPolynomial (w935068 g M) L) :
    Continuous fun z => MvPolynomial.eval₂ i (fun c => w304546 M τ z c) P := by
  have hθ : ∀ c, Continuous fun z => w304546 M τ z c := fun c =>
    continuous_iff_continuousAt.2 fun z => (hAn g M τ hτ c z (Set.mem_univ z)).continuousAt
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C]; exact continuous_const
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p c hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (hθ c)

private lemma w168591 {L : Type} [Field L] {i : L →+* ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F}
    (hρ : w099430 L i τ M F ρ) :
    RingHom.ker ρ = w669031 L i τ M (Equiv.refl _) (fun _ => 1) := by
  rw [hρ]
  simp only [w798904, w669031, one_mul, Equiv.refl_apply]

private lemma w879654 (hAn : w944295) (w115381 : w590119) (hM : 0 < M)
    {L : Type} [Field L] (i : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F}
    (hρ : w099430 L i τ M F ρ) (h0 : ρ (X (w450659 hM)) ≠ 0)
    (c : w935068 g M) :
    ∃ Q : MvPolynomial (w935068 g M) L,
      (Continuous fun z => MvPolynomial.eval₂ i (fun c => w304546 M τ z c) Q) ∧
      (∀ᵐ z, MvPolynomial.eval₂ i (fun c => w304546 M τ z c) Q ≠ 0) ∧
      ∀ z, MvPolynomial.eval₂ i (fun c => w304546 M τ z c) Q ≠ 0 →
        w304546 M τ z (w450659 hM) ≠ 0 →
        w692027 i τ (Equiv.refl _) (fun _ => 1) ρ
            (ρ (X c) / ρ (X (w450659 hM))) z =
          w304546 M τ z c / w304546 M τ z (w450659 hM) := by
  have hex : ∃ PQ : MvPolynomial (w935068 g M) L × MvPolynomial (w935068 g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ (X c) / ρ (X (w450659 hM)) = ρ PQ.1 / ρ PQ.2 :=
    ⟨(X c, X (w450659 hM)), h0, rfl⟩
  obtain ⟨hQ, hPQ⟩ := hex.choose_spec
  have w431276 : hex.choose.2 ∉ w798904 L i τ M := by
    rw [← hρ]; exact fun h => hQ (RingHom.mem_ker.mp h)
  have hrel : X c * hex.choose.2 - hex.choose.1 * X (w450659 hM) ∈
      w798904 L i τ M := by
    rw [← hρ, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
    exact (div_eq_div_iff h0 hQ).mp hPQ
  refine ⟨hex.choose.2, w969470 hAn i hτ _, w115381 g M τ hτ L i _ w431276,
    fun z hQz w973184 => ?_⟩
  have hz := congrFun (RingHom.mem_ker.mp hrel) z
  rw [w116631] at hz
  simp only [eval₂_sub, eval₂_mul, eval₂_X] at hz
  simp only [w692027, hex, ↓reduceDIte]
  simp only [w029429, one_mul, Equiv.refl_apply]
  rw [div_eq_div_iff hQz w973184]
  exact (sub_eq_zero.mp hz).symm

theorem w174463 : w612372 := by
  intro w064394 w143018 hAn w115381 w016013 w511750 g
  obtain ⟨M₁, hM₁, hS⟩ := w143018 g
  obtain ⟨M₂, hM₂, hI⟩ := w016013 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm => ?_⟩
  have w441061 := w168591 hρ
  have hnorm : ∀ c : w935068 g M, ‖(fun _ => (1 : ℂ)) c‖ = 1 := fun _ => by simp
  have hsep := hS M hM (Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd) τ hτ L i y hy F ρ hρ i τ
    (Equiv.refl _) (fun _ => 1) hτ hnorm w441061
  obtain ⟨c, hc⟩ := w064394 g M hM L F ρ i τ (Equiv.refl _) (fun _ => 1) m hτ hnorm w441061 hsep hm
  refine ⟨c, ?_, hc⟩
  rintro rfl
  have w579418 : ∀ r : Fin g → w508860 hM ρ, ∀ᵐ z, (Matrix.of fun j k : Fin g =>
      fderiv ℂ (w692027 i τ (Equiv.refl _) (fun _ => 1) ρ
        ((r j : w508860 hM ρ) : F)) z (Pi.single k 1)).det = 0 := by
    intro r
    obtain ⟨J, -, w513829⟩ := w511750 g M hM τ hτ L i F ρ hρ m r
    filter_upwards [w513829, hc] with z hz hcz
    rw [← hz, hcz, mul_zero]
  by_cases h0 : ρ (X (w450659 hM)) = 0
  · have hg : g = 0 := by
      by_contra hg
      have hbot : w508860 hM ρ ≤ ⊥ := by
        refine IntermediateField.adjoin_le_iff.2 ?_
        rintro _ ⟨c, rfl⟩
        have w918091 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0 := h0
        simp only [w918091, div_zero, SetLike.mem_coe]
        exact zero_mem _
      obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1
        (hbot (m.coord ⟨0, Nat.pos_of_ne_zero hg⟩ : w508860 hM ρ).2)
      apply m.isTranscendenceBasis.1.transcendental ⟨0, Nat.pos_of_ne_zero hg⟩
      have hk : ((m.coord ⟨0, Nat.pos_of_ne_zero hg⟩ : w508860 hM ρ)) =
          algebraMap L (w508860 hM ρ) a := Subtype.ext ha.symm
      rw [hk]
      exact isAlgebraic_algebraMap a
    have : IsEmpty (Fin g) := by rw [hg]; infer_instance
    obtain ⟨z, -, hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (isOpen_univ.measure_ne_zero volume Set.univ_nonempty) (ae_restrict_of_ae (w579418 isEmptyElim))
    simp [Matrix.det_isEmpty] at hz
  have hθ : ∀ c, Continuous fun z => w304546 M τ z c := fun c =>
    continuous_iff_continuousAt.2 fun z => (hAn g M τ hτ c z (Set.mem_univ z)).continuousAt
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, w304546 M τ z₀ (w450659 hM) ≠ 0 := by
    by_contra w264725
    push Not at w264725
    apply h0
    have hX : X (w450659 hM) ∈ RingHom.ker ρ := by
      rw [hρ, w798904, RingHom.mem_ker]
      funext z
      rw [w116631]
      simpa using w264725 z
    exact RingHom.mem_ker.mp hX
  obtain ⟨I, hI⟩ :=
    hI M hM (Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd) τ hτ (w450659 hM) z₀ hz₀
  choose Q w894379 w671893 hQ using fun j => w879654 hAn w115381 hM i hτ hρ h0 (I j)
  have w058356 : ContinuousAt (fun z => (Matrix.of fun j k : Fin g => fderiv ℂ
      (fun z => w304546 M τ z (I j) / w304546 M τ z (w450659 hM)) z
        (Pi.single k 1)).det) z₀ := by
    have w841431 : ContinuousAt (fun z => Matrix.of fun j k : Fin g => fderiv ℂ
        (fun z => w304546 M τ z (I j) / w304546 M τ z (w450659 hM)) z
          (Pi.single k 1)) z₀ :=
      continuousAt_pi.2 fun j => continuousAt_pi.2 fun k =>
        (((hAn g M τ hτ (I j) z₀ (Set.mem_univ _)).fun_div
          (hAn g M τ hτ _ z₀ (Set.mem_univ _)) hz₀).fderiv.continuousAt).clm_apply
          continuousAt_const
    exact continuous_id.matrix_det.continuousAt.comp w841431
  obtain ⟨U, hU, hUo, w695955⟩ :=
    eventually_nhds_iff.1 (((hθ _).continuousAt.eventually_ne hz₀).and (w058356.eventually_ne hI))
  obtain ⟨z, w453528, w158262, w500641⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hUo.measure_ne_zero volume ⟨z₀, w695955⟩)
    (ae_restrict_of_ae ((w579418 fun j => w944897 hM ρ (I j)).and (ae_all_iff.2 w671893)))
  obtain ⟨w333658, hDz⟩ := hU z w453528
  refine hDz (Eq.trans ?_ w158262)
  congr 1
  ext j k
  simp only [Matrix.of_apply]
  congr 1
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [((hθ _).continuousAt.eventually_ne w333658).and
    ((w894379 j).continuousAt.eventually_ne (w500641 j))] with w hw
  exact (hQ j w hw.2 hw.1).symm

end w439130.w611278
