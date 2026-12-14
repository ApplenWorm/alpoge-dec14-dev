import P.M30169
import P.M42299
import P.M57584

section

noncomputable section
namespace w403962.w322274.v879065.w735649
open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

theorem w497838 (w : FinitePlace F) {m : ℕ} (h : ¬ w262670.w793876 w ∣ m) :
    w (m : F) = 1 := by
  have hnot : (m : 𝓞 F) ∉ w.maximalIdeal.asIdeal := by
    rw [w262670.w552581]
    exact h
  have h' := (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := w.maximalIdeal) (m : 𝓞 F)).mpr hnot
  rw [FinitePlace.norm_embedding_eq] at h'
  simpa using h'

theorem w574520 (p : ℕ) [Fact p.Prime] (k : ℕ) : padicNorm p ((p : ℚ) ^ k) =
    ((p : ℚ)⁻¹) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, pow_succ]

theorem w059619 (w : FinitePlace F) {f : ℕ} (w029106 : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = w262670.w793876 w ^ f) (m : ℕ) :
    w (m : F) = ((padicNorm (w262670.w793876 w) m : ℚ) :
        ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have := w.maximalIdeal.isPrime
  have : Fact (w262670.w793876 w).Prime := ⟨w262670.w169544 w⟩
  have he : 0 < w.maximalIdeal.asIdeal.ramificationIdx ℤ := Ideal.ramificationIdx_pos _ ℤ
  rcases eq_or_ne m 0 with rfl | hm
  · simp [(Nat.mul_pos he w029106).ne']
  obtain ⟨k, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm _ (w262670.w169544
      w).ne_one
  rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, w497838 w hm',
    w262670.w012371, hf, Nat.cast_mul, padicNorm.mul, Nat.cast_pow (α := ℚ),
        w574520,
    (padicNorm.nat_eq_one_iff m').mpr hm']
  push_cast
  ring

theorem w578010 (w : FinitePlace F) {f : ℕ} (w029106 : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = w262670.w793876 w ^ f) (z : ℤ) :
    w (z : F) = ((padicNorm (w262670.w793876 w) z : ℚ) :
        ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have : Fact (w262670.w793876 w).Prime := ⟨w262670.w169544 w⟩
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using w059619 w w029106 hf m
  · simpa [padicNorm.neg] using w059619 w w029106 hf m

theorem w896020 (w : FinitePlace F) {f : ℕ} (w029106 : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = w262670.w793876 w ^ f) (x : ℚ) :
    w (x : F) = ((padicNorm (w262670.w793876 w) x : ℚ) :
        ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have : Fact (w262670.w793876 w).Prime := ⟨w262670.w169544 w⟩
  conv_rhs => rw [← Rat.num_div_den x, padicNorm.div]
  rw [Rat.cast_def, map_div₀, w578010 w w029106 hf, w059619 w w029106 hf, Rat.cast_div, div_pow]

theorem w631005 (w : FinitePlace F) {x : F} (h : w x < 1) :
    w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := by
  obtain ⟨h2, w107972⟩ := w262670.w181282 F w
  have hN : (1 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by exact_mod_cast (by omega : 1 ≤ _)
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero]
    positivity
  obtain ⟨k, hk⟩ := w107972 x hx
  rw [hk] at h ⊢
  have hlt : -k < 0 := by
    by_contra hc
    exact (not_le.mpr h) (one_le_zpow₀ hN (not_lt.mp hc))
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ hN (by omega)

end w403962.w322274.v879065.w735649

namespace w403962.w322274.v879065
open NumberField IsDedekindDomain w322274.v879065.w735649

theorem w166436 : w735649 := by
  intro F _ _
  classical
  have hex : ∀ w : FinitePlace F, ∃ f, 0 < f ∧ Ideal.absNorm w.maximalIdeal.asIdeal =
      w262670.w793876 w ^ f := by
    intro w
    have := w.maximalIdeal.isMaximal
    obtain ⟨p, f, hf, hpP, hp, hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.maximalIdeal.asIdeal
    have hpq : w262670.w793876 w = p :=
      (Nat.prime_dvd_prime_iff_eq (w262670.w169544 w) hp).mp
          ((w262670.w552581 w p).mp hpP)
    exact ⟨f, hf, hpq ▸ hN⟩
  choose f w029106 hf using hex
  set e : FinitePlace F → ℕ := fun w => w.maximalIdeal.asIdeal.ramificationIdx ℤ
  have he : ∀ w, 0 < e w := fun w => by
    have := w.maximalIdeal.isPrime
    exact Ideal.ramificationIdx_pos _ ℤ
  refine ⟨fun w => ⟨w262670.w793876 w, w262670.w169544 w⟩, fun w => e w * f w, fun w =>
    ⟨Nat.mul_pos (he w) (w029106 w), w896020 w (w029106 w) (hf w), ?_, fun x hx =>
        w631005 w hx⟩, fun S => ?_⟩
  · rw [hf w]
    exact Nat.pow_le_pow_right (w262670.w169544 w).pos (Nat.le_mul_of_pos_left _ (he w))
  ·
    have hdvd : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ^ (e w - 1) ∣ differentIdeal ℤ
        (𝓞 F) := by
      intro w
      have hq := w262670.w169544 w
      have : (Ideal.span {((w262670.w793876 w : ℕ) : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
      refine pow_sub_one_dvd_differentIdeal (p := Ideal.span {((w262670.w793876 w : ℕ) : ℤ)}) ℤ
        w.maximalIdeal.asIdeal _ (by simpa [Ideal.span_singleton_eq_bot] using hq.ne_zero) ?_
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
      have h := pow_multiplicity_dvd w.maximalIdeal.asIdeal
          (Ideal.span {((w262670.w793876 w : ℕ) : 𝓞 F)})
      rwa [w262670.w401058] at h
    have hsum := w759676.w809436 S (fun w => w.maximalIdeal) (fun w => e w - 1)
      (Finset.prod_dvd_of_coprime (fun a _ b _ hab => w759676.v879737
        (fun h => hab (FinitePlace.maximalIdeal_injective h)) _ _) fun w _ => hdvd w)
    refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => ?_) hsum
    have he1 : 1 ≤ e w := he w
    rw [hf w]
    push_cast [Nat.cast_sub he1]
    rw [Real.log_pow]
    ring

end w403962.w322274.v879065
