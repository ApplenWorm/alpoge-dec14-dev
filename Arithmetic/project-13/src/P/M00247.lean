import P.M35784

noncomputable section
namespace w439130.w906888.w487073
open NumberField Module v896959
open scoped nonZeroDivisors

namespace w264002

variable (F : Type) [Field F] [NumberField F]

abbrev w193131 : FractionalIdeal (𝓞 F)⁰ F :=
  (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)

lemma w071383 : w193131 F ≠ 0 := by
  rw [w193131, ne_eq, FractionalIdeal.coeIdeal_eq_zero]
  exact differentIdeal_ne_bot

lemma w577042 : ((FractionalIdeal.absNorm (w193131 F) : ℚ) : ℝ) = |(discr F :
    ℝ)| := by
  rw [w193131, FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F)]
  simp [Nat.cast_natAbs]

lemma w904142 : 0 ≤ w836812 F := by
  unfold w836812
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  have h := discr_ne_zero F
  have : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
  exact this

lemma w490357 : Real.exp (w836812 F) ^ finrank ℚ F = |(discr F : ℝ)| := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have hD : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  rw [← Real.exp_nat_mul, w836812, mul_div_cancel₀ _ hd.ne', Real.exp_log hD]

lemma w210967 : ∏ w : InfinitePlace F, Real.exp (w836812 F) ^ w.mult = |(discr F : ℝ)| := by
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, w490357]

lemma w483636 {x : F} (hx : ∀ y : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F (x * y) = m) :
    x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro a ha
  obtain ⟨y, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
  obtain ⟨m, hm⟩ := hx y
  exact ⟨m, by rw [Algebra.traceForm_apply, hm]; simp⟩

lemma w043198 {u x : F} (hu : u ∈ w193131 F)
    (hx : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    u * x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have h := FractionalIdeal.mul_mem_mul hu hx
  rwa [w193131, coeIdeal_differentIdeal ℤ ℚ F (𝓞 F),
    inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)] at h

lemma w220405 {x : F} {r : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ r) : house x ≤ r := by
  rw [house, canonicalEmbedding.norm_le_iff]
  intro φ
  exact h (InfinitePlace.mk φ)

lemma w155355 {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) :
    Real.log 6 + 2 * L + 2 * R ≤ 3 * (1 + L + R) := by
  have w911673 : Real.log 6 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.add_one_le_exp 1
    calc (6 : ℝ) ≤ (1 + 1) ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [mul_nonneg hL hR]

end w264002

open w264002 in
theorem w434280 : w264002 := by
  intro hB F _ _
  set N : InfinitePlace F → ℝ := fun _ => Real.exp (w836812 F)
  obtain ⟨u, hu, hw⟩ := hB F (w193131 F) N (w071383 F) (fun _ => Real.exp_pos _)
    (by rw [w577042, w210967])
  obtain ⟨δ, -, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hu
  have hd : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr finrank_pos
  have hR := w904142 F
  have hμ : 0 < w640820 F * Real.exp (w836812 F) := by
    unfold w640820; positivity
  refine ⟨δ, ?_, ?_, fun x hx => ?_⟩
  · rintro rfl
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have := (hw w).1
    simp only [N, map_zero] at this
    linarith
  · have hh : house ((δ : 𝓞 F) : F) ≤ 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * w836812 F) := by
      apply w220405 F fun w => (hw w).2.trans (le_of_eq ?_)
      simp only [N, w640820]
      rw [show 2 * w836812 F = w836812 F + w836812 F by ring, Real.exp_add]
      ring
    have h1 : (1 : ℝ) ≤ 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * w836812 F) := by
      have := Real.one_le_exp (by linarith : 0 ≤ 2 * w836812 F)
      nlinarith
    calc w168457 δ ≤ Real.log (6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * w836812 F)) :=
          Real.log_le_log (by positivity) (max_le h1 hh)
      _ = Real.log 6 + 2 * Real.log (finrank ℚ F) + 2 * w836812 F := by
          rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_exp]
          push_cast; ring
      _ ≤ 3 * w697787 F := w155355 (Real.log_nonneg hd) hR
  · exact (FractionalIdeal.mem_one_iff _).mp (w043198 F hu (w483636 F hx))
