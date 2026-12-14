module

public import P.M48077

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.v631890
open w439130.V.v801307 NumberField Module w351061
open w439130.v896959 (w168457 w627752)

private lemma w727703 (n : ℤ) (hn : n ≠ 0) : v023688 n = Real.log (n.natAbs : ℝ) := by
  unfold v023688
  have h1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
  rw [Nat.cast_natAbs, Int.cast_abs] at h1 ⊢
  rw [max_eq_right h1]

private lemma w630491 {F : Type} [Field F] [NumberField F] {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)

private lemma w940089 (F : Type) [Field F] [NumberField F] :
    ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

theorem w826925 : w480929 := by
  intro w727006 w392772 d φ _
  refine ⟨2 * d ^ 2 + 2 * d + 1, ?_⟩
  intro F _ _ hd L₀ L H w706792 w795290 w156143
  obtain ⟨hD1, hx⟩ := w727006 F
  have w372449 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hH : 1 ≤ H := hD1.trans w795290
  set gg := Ideal.span (insert L₀ (Set.range L))
  have hle : Ideal.span {L₀} ≤ gg := Ideal.span_mono (by simp)
  obtain ⟨w916375, w391890⟩ := Ideal.dvd_iff_le.mpr hle
  have w275892 : Ideal.span {L₀} ≠ ⊥ := by simpa using w706792
  have w993720 : w916375 ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at w391890; exact w275892 w391890
  have w467567 : gg ≠ ⊥ := by intro h; rw [h, Ideal.bot_mul] at w391890; exact w275892 w391890
  have w143865 : Algebra.norm ℤ L₀ ≠ 0 := by simpa using w706792
  have hsplit : v023688 (Algebra.norm ℤ L₀) = Real.log (Ideal.absNorm gg) + Real.log (Ideal.absNorm w916375) := by
    rw [w727703 _ w143865, ← Ideal.absNorm_span_singleton, w391890, map_mul, Nat.cast_mul,
      Real.log_mul (by linarith [w630491 w467567]) (by linarith [w630491 w993720])]
  have w998055 : 0 ≤ Real.log (Ideal.absNorm gg) := Real.log_nonneg (w630491 w467567)
  have w851368 : 0 ≤ Real.log (Ideal.absNorm w916375) := Real.log_nonneg (w630491 w993720)
  have w711516 : v023688 (Algebra.norm ℤ L₀) ≤ d * H := by
    have := (hx L₀ L₀).2.2.2.2.2.2.1
    rw [hd] at this
    nlinarith
  set t : InfinitePlace F → ℝ := fun _ => Real.log (Ideal.absNorm w916375) / d
  have w779346 : ∑ w : InfinitePlace F, (w.mult : ℝ) * t w = Real.log (Ideal.absNorm w916375) := by
    simp only [t, ← Finset.sum_mul, w940089, hd]
    field_simp
  obtain ⟨U, w236978, w416294, hUt⟩ := w392772 F w916375 w993720 t w779346.ge
  rw [hd] at hUt
  have w175679 : ∀ w, t w ≤ H := fun w => by
    simp only [t]
    rw [div_le_iff₀ w372449]
    linarith
  have w732912 : (U : F) ≠ 0 := by exact_mod_cast w416294
  have w817497 : w168457 U ≤ (2 * d + 1) * H := by
    rw [(hx U U).2.2.2.2.2.2.2.2.1 _ (by positivity)]
    intro w
    rw [← Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr w732912)]
    have := (abs_le.mp (hUt w)).2
    nlinarith [w175679 w]
  have w572919 : v023688 (Algebra.norm ℤ U) = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (U : F)) :=
    (hx U U).2.2.2.2.2.2.2.1 w416294
  have w978846 : v023688 (Algebra.norm ℤ U) ≤ Real.log (Ideal.absNorm w916375) + 2 * d ^ 2 * w627752 F := by
    rw [w572919, ← w779346]
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (U : F)) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w + 2 * d * w627752 F) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hUt w)).2])
        (by positivity)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, w940089, hd] at this
    nlinarith
  have w144738 : Real.log (Ideal.absNorm w916375) ≤ v023688 (Algebra.norm ℤ U) + 2 * d ^ 2 * w627752 F := by
    rw [w572919, ← w779346]
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w - 2 * d * w627752 F) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (U : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hUt w)).1])
        (by positivity)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w940089, hd] at this
    nlinarith
  have hUle : Ideal.span {U} ≤ w916375 := (Ideal.span_singleton_le_iff_mem w916375).mpr w236978
  obtain ⟨mm, hmm⟩ := Ideal.dvd_iff_le.mpr hUle
  have w059895 : Ideal.span {U} ≠ ⊥ := by simpa using w416294
  have w241607 : mm ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at hmm; exact w059895 hmm
  have w446949 : Algebra.norm ℤ U ≠ 0 := by simpa using w416294
  have w452591 : Real.log (Ideal.absNorm mm) ≤ 2 * d ^ 2 * w627752 F := by
    have w448554 : v023688 (Algebra.norm ℤ U) = Real.log (Ideal.absNorm w916375) + Real.log (Ideal.absNorm mm) := by
      rw [w727703 _ w446949, ← Ideal.absNorm_span_singleton, hmm, map_mul, Nat.cast_mul,
        Real.log_mul (by linarith [w630491 w993720]) (by linarith [w630491 w241607])]
    linarith
  set M : 𝓞 F := ((Ideal.absNorm mm : ℤ) : 𝓞 F)
  have w344011 : M ∈ mm := by simp only [M, Int.cast_natCast]; exact Ideal.absNorm_mem mm
  have w646646 : M ≠ 0 := by
    simp only [M, Int.cast_natCast, ne_eq, Nat.cast_eq_zero]
    exact Ideal.absNorm_eq_zero_iff.not.mpr w241607
  have w566835 : w168457 M = Real.log (Ideal.absNorm mm) := by
    rw [(hx M M).2.2.2.2.2.2.2.2.2, w727703 _ (by exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr w241607)]
    simp
  have hmul : M * L₀ ∈ Ideal.span {U} * gg := by
    have heq : mm * Ideal.span {L₀} = Ideal.span {U} * gg := by rw [w391890, hmm]; ring
    rw [← heq]
    exact Ideal.mul_mem_mul w344011 (Ideal.mem_span_singleton_self L₀)
  obtain ⟨x, w449069, hUx⟩ := Ideal.mem_span_singleton_mul.mp hmul
  have w743039 : 0 ≤ w627752 F := by linarith
  refine ⟨U, M, x, w416294, w646646, ?_, ?_, w449069, hUx.symm, ?_⟩
  · nlinarith
  · rw [w566835]; nlinarith
  · rw [hsplit]; nlinarith

end w439130.v262029.w487073.v631890
