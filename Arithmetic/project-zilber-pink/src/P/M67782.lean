import Mathlib
import P.M33870
import P.M62015
import P.M58045
import P.M71685
import P.M07227
import P.M01585

namespace v648205
namespace w636409

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [NumberField L] [IsGalois K L] in
private theorem w141057 (v : HeightOneSpectrum (𝓞 K)) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨Q, hQ, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  exact ⟨Q, hQ, (Ideal.over_def Q v.asIdeal).symm⟩

private theorem w738226 (Q : Ideal (𝓞 L)) (hQ : Q.IsMaximal) :
    ∃ σ' : Gal(L/K), IsArithFrobAt (𝓞 K) σ' Q := by
  have := hQ
  exact IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q

open scoped Classical in
private theorem w613729 (hr : w590000) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) (hk : 1 ≤ k) (Q : Ideal (𝓞 L))
    (w544475 : Q.IsMaximal) (hQ : Q.under (𝓞 K) = v.asIdeal) (σ' : Gal(L/K))
    (hσ' : IsArithFrobAt (𝓞 K) σ' Q) :
    w154636 hr σ v k = if σ⁻¹ * σ' ^ k ∈ Q.inertia Gal(L/K) then
      (Nat.card (Gal(L/K) ⧸ Q.inertia Gal(L/K)) : ℂ) else 0 := by
  have := w544475
  have hc : ∀ ψ : Gal(L/K) →* ℂˣ, (w043416 hr ψ).toFun v.asIdeal =
      if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then ((ψ σ' : ℂˣ) : ℂ) else 0 := by
    intro ψ
    rw [← hQ]
    exact (hr K L ψ).choose_spec.1 Q σ' hσ'
  unfold w154636 w203552
  rw [← w412701 hab (Q.inertia Gal(L/K)) (σ⁻¹ * σ' ^ k)]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [hc ψ, w012512]
  split_ifs with h
  · simp [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
  · rw [zero_pow (by omega), mul_zero]

theorem w419498 {v : HeightOneSpectrum (𝓞 K)} (w573381 : v ∈ w133686 K L)
    (τ : Gal(L/K)) : v ∉ w698405 τ := by
  rintro ⟨Q, w544475, hQ, hI, -⟩
  exact w573381 Q w544475 hQ hI

open scoped Classical in
theorem w826633 (hr : w590000) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) {k : ℕ} (hk : 1 ≤ k) (w573381 : v ∉ w133686 K L) :
    w154636 hr σ v k =
      if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ w698405 τ then (Nat.card Gal(L/K) : ℂ) else 0 := by
  obtain ⟨Q, w544475, hQ, hI⟩ : ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal ∧
      Q.inertia Gal(L/K) = ⊥ := by
    by_contra w713276
    push Not at w713276
    exact w573381 fun Q hm hu => w713276 Q hm hu
  obtain ⟨σ', hσ'⟩ := w738226 (K := K) Q w544475
  rw [w613729 hr hab σ v k hk Q w544475 hQ σ' hσ', hI]
  have hcard : Nat.card (Gal(L/K) ⧸ (⊥ : Subgroup Gal(L/K))) = Nat.card Gal(L/K) := by
    rw [← Subgroup.index_eq_card, Subgroup.index_bot]
  rw [hcard]
  have key : σ⁻¹ * σ' ^ k ∈ (⊥ : Subgroup Gal(L/K)) ↔
      ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ w698405 τ := by
    rw [Subgroup.mem_bot, inv_mul_eq_one]
    constructor
    · intro h
      exact ⟨σ', h.symm, Q, w544475, hQ, hI, hσ'⟩
    · rintro ⟨τ, hτ, Q', w369679, hQ', hI', w979665⟩
      have := w544475
      have := w369679
      have : v.asIdeal.IsMaximal := v.isMaximal
      have : Q.LiesOver v.asIdeal := ⟨hQ.symm⟩
      have : Q'.LiesOver v.asIdeal := ⟨hQ'.symm⟩
      obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal Q Q' Gal(L/K)
      have h1 := hσ'.conj g
      rw [hg, hab g σ', mul_assoc, mul_inv_cancel, mul_one] at h1
      have h2 := w979665.mul_inv_mem_inertia h1
      rw [hI', Subgroup.mem_bot, mul_inv_eq_one] at h2
      subst h2
      exact hτ.symm
  simp only [key]

theorem w590750 (hr : w590000) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) {k : ℕ} (hk : 1 ≤ k) (w573381 : v ∈ w133686 K L) :
    (w154636 hr σ v k).im = 0 ∧ 0 ≤ (w154636 hr σ v k).re ∧
      (w154636 hr σ v k).re ≤ (Nat.card Gal(L/K) : ℝ) / 2 := by
  obtain ⟨Q, w544475, hQ⟩ := w141057 (L := L) v
  obtain ⟨σ', hσ'⟩ := w738226 (K := K) Q w544475
  have w713276 := w573381 Q w544475 hQ
  rw [w613729 hr hab σ v k hk Q w544475 hQ σ' hσ']
  have hmul : Nat.card (Q.inertia Gal(L/K)) * Nat.card (Gal(L/K) ⧸ Q.inertia Gal(L/K)) =
      Nat.card Gal(L/K) := by
    rw [← Subgroup.index_eq_card]
    exact Subgroup.card_mul_index _
  have h2 : 2 ≤ Nat.card (Q.inertia Gal(L/K)) := (Subgroup.one_lt_card_iff_ne_bot _).mpr w713276
  split_ifs
  · refine ⟨Complex.natCast_im _, by simp, ?_⟩
    rw [Complex.natCast_re, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : Nat.card (Gal(L/K) ⧸ Q.inertia Gal(L/K)) * 2 ≤ Nat.card Gal(L/K) := by
      rw [← hmul]
      nlinarith [h2]
    exact_mod_cast this
  · simp
    positivity

end

end w636409
end v648205
