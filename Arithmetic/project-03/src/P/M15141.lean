module
public import P.M24037

@[expose] public section

noncomputable section
namespace w387988.w897473.w861345
open Polynomial IntermediateField Module Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι]

theorem w297782.w768774 {t : K} {ω ω' : ι → K} (w159613 : w297782 k t ω)
    (w399353 : w600341 k t ω')
    (hle : ∑ l, w725331 k t (ω' l) ≤ ∑ l, w725331 k t (ω l)) : w297782 k t ω' :=
  ⟨w399353, fun w354301 h'' => hle.trans (w159613.2 w354301 h'')⟩

theorem w331689
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t w : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hw : IsIntegral (Algebra.adjoin k {t}) w) (h0 : w725331 k t w = 0) :
    ∃ a : k, algebraMap k K a = w := by
  have hB := w875798 (w950542 ht) hw
  rw [h0, pow_zero, mul_one] at hB
  exact hK w (w333857 ht hw hB)

theorem w971381
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (w159613 : w297782 k t ω)
    (i0 : ι) : ∃ ω' : ι → K, w297782 k t ω' ∧ ω' i0 = 1 := by
  classical
  obtain ⟨c, hc⟩ := w159613.1.w223354 1 isIntegral_one
  obtain ⟨w702372, w308160⟩ : ∃ w702372, c w702372 ≠ 0 := by
    by_contra w264725
    push Not at w264725
    simp [w264725] at hc
  have w795580 := w159613.v119009 hK ht hcard c (D := 0) (by simpa [← hc] using isIntegral_one)
    w702372 w308160
  obtain ⟨a, ha⟩ := w331689 hK ht (w159613.1.integral w702372)
    (by omega)
  have hli := w159613.1.v548843 hcard
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hli.ne_zero w702372 (by rw [← ha, map_zero])
  have w500772 : w600341 k t (Function.update ω w702372 1) := by
    convert w159613.1.v667196 w702372 (inv_ne_zero ha0) 0 using 2
    simp only [← ha, Pi.zero_apply, map_zero, zero_mul, sum_const_zero, add_zero, map_inv₀]
    exact (inv_mul_cancel₀ ((map_ne_zero_iff _ (algebraMap k K).injective).2 ha0)).symm
  have w855199 : w297782 k t (Function.update ω w702372 1) := by
    refine w159613.v558824 w500772 fun l => ?_
    rcases eq_or_ne l w702372 with rfl | hl
    · rw [Function.update_self, w447290]
      exact Nat.zero_le _
    · rw [Function.update_of_ne hl]
  refine ⟨Function.update ω w702372 1 ∘ Equiv.swap i0 w702372,
    w855199.w768774 (w500772.v986267 _) ?_, by simp⟩
  exact le_of_eq (Equiv.sum_comp (Equiv.swap i0 w702372)
    fun l => w725331 k t (Function.update ω w702372 1 l))

theorem w062081 [CharZero k] {t : K} (ht : Transcendental k t)
    [FiniteDimensional k⟮t⟯ K] {ω : ι → K} (w159613 : w297782 k t ω) (i0 : ι)
    (h1 : ω i0 = 1) : ∃ ω' : ι → K, w297782 k t ω' ∧ ω' i0 = 1 ∧
      ∀ l, l ≠ i0 → Algebra.trace k⟮t⟯ K (ω' l) = 0 := by
  classical
  have w846707 := w950542 ht
  have hp : ∀ l, ∃ p : k[X], ((Algebra.trace k⟮t⟯ K (ω l) : k⟮t⟯) : K) = aeval t p :=
    fun l => w115234 ht k⟮t⟯ rfl (w159613.1.integral l)
  choose p hp using hp
  have w795580 : ∀ l, (p l).natDegree ≤ w725331 k t (ω l) := by
    intro l
    have hB := w875798 w846707 (w159613.1.integral l)
    obtain ⟨q, hq⟩ := w115234 (w129262 ht) k⟮t⟯ (w341737 t).symm hB
    have hmem : t⁻¹ ^ w725331 k t (ω l) ∈ k⟮t⟯ :=
      pow_mem (inv_mem (mem_adjoin_simple_self k t)) _
    have w387345 : ω l * t⁻¹ ^ w725331 k t (ω l) =
        (⟨t⁻¹ ^ w725331 k t (ω l), hmem⟩ : k⟮t⟯) • ω l := by
      rw [w689311, mul_comm]
    rw [w387345, LinearMap.map_smul, smul_eq_mul, MulMemClass.coe_mul, hp l] at hq
    apply w184419 ht (q := q)
    rw [← hq, mul_comm _ (aeval t (p l)), mul_assoc, ← mul_pow, inv_mul_cancel₀ w846707, one_pow,
      mul_one]
  have w143865 : (finrank k⟮t⟯ K : k) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  let r : ι → k[X] := fun l => if l = i0 then 0 else -(C ((finrank k⟮t⟯ K : k)⁻¹) * p l)
  have hr0 : r i0 = 0 := by simp [r]
  have w399353 := w159613.1.w381272 i0 r hr0
  have w855199 := w159613.v558824 w399353 fun l => by
    apply w590650
    rw [add_mul]
    refine (w875798 w846707 (w159613.1.integral l)).add ?_
    refine w521881 w846707 (w159613.1.integral i0) ?_
    rw [h1, w447290, add_zero]
    by_cases hl : l = i0
    · simp [r, hl]
    · simp only [r, hl, ↓reduceIte, natDegree_neg]
      exact (natDegree_C_mul_le _ _).trans (w795580 l)
  refine ⟨_, w855199, by simp [hr0, h1], fun l hl => ?_⟩
  apply Subtype.ext
  have hρ : aeval t (r l) * ω i0 =
      algebraMap k⟮t⟯ K ⟨aeval t (r l), w792643 t _⟩ := by
    rw [h1, mul_one]
    rfl
  rw [hρ, map_add, Algebra.trace_algebraMap, AddMemClass.coe_add, hp l]
  have w941284 : (finrank k⟮t⟯ K : K) ≠ 0 := by
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    exact Nat.cast_ne_zero.2 finrank_pos.ne'
  simp only [hl, ↓reduceIte, aeval_neg, map_mul, aeval_C, map_inv₀, map_natCast,
    SetLike.mk_smul_of_tower_mk, smul_neg, nsmul_eq_mul, ZeroMemClass.coe_zero, r]
  rw [← mul_assoc, mul_inv_cancel₀ w941284, one_mul, add_neg_cancel]

theorem w297782.w231293
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (w159613 : w297782 k t ω)
    {i0 : ι} (h1 : ω i0 = 1) {l : ι} (hl : l ≠ i0) : 0 < w725331 k t (ω l) := by
  classical
  rw [Nat.pos_iff_ne_zero]
  intro h0
  obtain ⟨a, ha⟩ := w331689 hK ht (w159613.1.integral l) h0
  have hli := w159613.1.v548843 hcard
  have key := Fintype.linearIndependent_iff.1 hli
    (Pi.single l 1 - Pi.single i0 (algebraMap k k⟮t⟯ a)) ?_ l
  · simp [hl] at key
  · simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h1, ← ha, Algebra.smul_def, mul_one, sub_eq_zero]
    rfl

theorem w297782.w406232
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (w159613 : w297782 k t ω)
    {f : K} (hf : IsIntegral (Algebra.adjoin k {t⁻¹}) f) :
    ∃ c : ι → k[X], f = ∑ l, aeval t⁻¹ (c l) * (ω l / t ^ w725331 k t (ω l)) := by
  have w846707 := w950542 ht
  obtain ⟨N, hN⟩ : ∃ N, IsIntegral (Algebra.adjoin k {t}) (f * t ^ N) := by
    have h := w920797 (inv_ne_zero w846707) hf
    rwa [inv_inv] at h
  obtain ⟨c, hc⟩ := w159613.1.w223354 _ hN
  have hfe : (∑ l, aeval t (c l) * ω l) * t⁻¹ ^ N = f := by
    rw [← hc, mul_assoc, ← mul_pow, mul_inv_cancel₀ w846707, one_pow, mul_one]
  have w795580 := w159613.v119009 hK ht hcard c (D := N) (by rw [hfe]; exact hf)
  refine ⟨fun l => reflect (N - w725331 k t (ω l)) (c l), ?_⟩
  rw [← hfe, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases w005232 : c l = 0
  · simp [w005232]
  have hl := w795580 l w005232
  rw [← w914094 w846707 (show (c l).natDegree ≤ N - w725331 k t (ω l) by omega)]
  obtain ⟨E, hE⟩ : ∃ E, N = E + w725331 k t (ω l) := ⟨N - w725331 k t (ω l), by omega⟩
  rw [hE, Nat.add_sub_cancel, pow_add]
  field_simp
  rw [mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ w846707, one_pow, mul_one]

end w387988.w897473.w861345
