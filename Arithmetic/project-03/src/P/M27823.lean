module
public import P.M38986

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory

private theorem w127292 {L : Type} [Field L] {M : ℕ} (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 0 M) L →ₐ[L] F)
    (k : w508860 hM ρ) : (k : F) ∈ Set.range (algebraMap L F) := by
  have hle : w508860 hM ρ ≤ ⊥ := by
    unfold w508860
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    obtain rfl : c = (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) := Subsingleton.elim _ _
    by_cases hx : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : w935068 0 M)) = 0
    · simp [hx]
    · simp [div_self hx]
  exact IntermediateField.mem_bot.mp (hle k.2)

private theorem w780956 {L : Type} [Field L] {M : ℕ} (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 0 M) L →ₐ[L] F)
    (k : w508860 hM ρ) : IsAlgebraic L k := by
  obtain ⟨a, ha⟩ := w127292 hM ρ k
  have hk : k = algebraMap L (w508860 hM ρ) a := Subtype.ext ha.symm
  rw [hk]
  exact isAlgebraic_algebraMap a

private theorem w087826 {L : Type} [Field L] {M : ℕ} {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (w935068 0 M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin 0) (Fin 0) ℂ) (σ : w935068 0 M ≃ w935068 0 M)
    (ε : w935068 0 M → ℂ) (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    (P : MvPolynomial (w935068 0 M) L) (hP : ρ P ≠ 0) (z : Fin 0 → ℂ) :
    w029429 s τ σ ε P z ≠ 0 := by
  intro hz
  apply hP
  rw [← RingHom.mem_ker, w441061, w669031, RingHom.mem_ker]
  funext w
  obtain rfl : w = z := Subsingleton.elim _ _
  exact (eval₂_comp_left (Pi.evalRingHom (fun _ : Fin 0 → ℂ => ℂ) w) _ _ P).trans hz

private theorem w029282 {L : Type} [Field L] {M : ℕ} (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 0 M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin 0) (Fin 0) ℂ) (σ : w935068 0 M ≃ w935068 0 M)
    (ε : w935068 0 M → ℂ) (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    (k : w508860 hM ρ) (hk : k ≠ 0) (z : Fin 0 → ℂ) :
    w692027 s τ σ ε ρ (k : F) z ≠ 0 := by
  obtain ⟨a, ha⟩ := w127292 hM ρ k
  have hex : ∃ PQ : MvPolynomial (w935068 0 M) L × MvPolynomial (w935068 0 M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := ⟨(C a, 1), by simp, by simp [← ha]⟩
  simp only [w692027, hex, ↓reduceDIte]
  obtain ⟨hQ, w142534⟩ := hex.choose_spec
  have hP : ρ hex.choose.1 ≠ 0 := by
    intro h
    rw [h, zero_div] at w142534
    exact hk (Subtype.ext w142534)
  exact div_ne_zero (w087826 ρ s τ σ ε w441061 _ hP z)
    (w087826 ρ s τ σ ε w441061 _ hQ z)

public theorem w649905 : w201738 := by
  intro M hM τ _ L _ _ i y _ _ F _ _ ρ _ s τ' σ ε _ _ w441061 n r c hc hae
  refine (?_ : ∃ e : Fin n → w508860 hM ρ, e ≠ 0 ∧ ∑ j, e j * r j = 0).imp
    fun e he => ⟨fun j => w780956 hM ρ (e j), he⟩
  by_cases w579418 : ∃ j, r j = 0
  · obtain ⟨j, hj⟩ := w579418
    refine ⟨Pi.single j 1, fun h =>
      (one_ne_zero : (1 : w508860 hM ρ) ≠ 0) (by simpa using congrFun h j), ?_⟩
    simp [Pi.single_apply, hj]
  push Not at w579418
  match n, r, c, hc, hae, w579418 with
  | 0, _, c, hc, _, _ => exact absurd (Subsingleton.elim c 0) hc
  | 1, r, c, hc, hae, w579418 =>
    exfalso
    have : (ae (volume : Measure (Fin 0 → ℂ))).NeBot :=
      ae_neBot.2 (by rw [volume_pi, Measure.pi_of_empty]; exact Measure.dirac_ne_zero)
    obtain ⟨z, hz⟩ := hae.exists
    have hc0 : c 0 ≠ 0 := fun h0 => hc (funext fun j => by fin_cases j; simpa using h0)
    rw [Fin.sum_univ_one] at hz
    exact mul_ne_zero hc0 (w029282 hM ρ s τ' σ ε w441061 (r 0) (w579418 0) z) hz
  | m + 2, r, _, _, _, w579418 =>
    refine ⟨Pi.single 0 (r 1) - Pi.single 1 (r 0), fun h => w579418 1 ?_, ?_⟩
    · simpa using congrFun h 0
    · simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring

end w439130.w611278
