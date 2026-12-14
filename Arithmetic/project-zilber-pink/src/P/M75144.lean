import P.M85888

noncomputable section
namespace w439130.F
open NumberField Module w439130.v896959

section
variable {F : Type} [Field F] [NumberField F]

lemma w389707 : 0 ≤ w627752 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold w627752
  linarith

lemma w108212 (x : 𝓞 F) (s : ℝ) (hs : 0 ≤ s)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp s) : w168457 x ≤ s := by
  have h1 : house (x : F) ≤ Real.exp s := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos s).le).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (x : F)) φ = φ (x : F) := by simp
    rw [e1]
    have h2 := h (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at h2
  unfold w168457
  rw [Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hs) h1

lemma w642719 (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    0 ≤ Real.log (Ideal.absNorm I : ℝ) := by
  apply Real.log_nonneg
  have : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

end

theorem w133786 : w496733 := by
  unfold w496733 w253752
  intro w475662 w257526 w170365 F _ _ X B hB hX
  have w372449 : (0 : ℝ) < (finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  have w994962 : (finrank ℚ F : ℝ) ≠ 0 := w372449.ne'
  obtain ⟨a', c', w926726, w157548⟩ := IsFractionRing.div_surjective (A := 𝓞 F) X
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero w926726
  have w662915 : (a' : F) / (c' : F) = X := w157548
  have w041378 : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have w093696 : (a' : F) = X * c' := by rw [← w662915]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, w513829⟩ := (Ideal.dvd_iff_le).2 hle
  have w603944 : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have w173942 : J ≠ ⊥ := by
    rintro rfl; rw [Ideal.mul_bot] at w513829; exact w603944 w513829
  have w564942 : Ideal.span {a', c'} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at w513829; exact w603944 w513829
  have w452859 : ∀ y ∈ J, ∃ z : 𝓞 F, (z : F) = X * y := by
    intro y hy
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [w513829]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨z, ?_⟩
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast hz
    apply mul_right_cancel₀ w041378
    rw [hz', w093696]; ring
  have w533056 : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => w173942 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have w744772 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => w564942 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Real.log (Ideal.absNorm J : ℝ) = L := ⟨_, rfl⟩
  have w262360 : 0 ≤ L := hL ▸ w642719 J w173942
  have w242677 : Real.exp L = (Ideal.absNorm J : ℝ) := by rw [← hL, Real.exp_log w533056]
  have hnorm : w370835 c' = Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + L := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [w513829, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold w370835
    rw [← hL, ← Real.log_mul w744772.ne' w533056.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  obtain ⟨S, hS⟩ : ∃ S : ℝ,
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X)) = S := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hSB : S ≤ (finrank ℚ F : ℝ) * B := by
    rw [← hS]
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * B := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
          exact max_le (Real.one_le_exp hB) (hX w)
      _ = (finrank ℚ F : ℝ) * B := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have w203289 := w257526 F a' c' hc0
  rw [w662915, hS, hnorm] at w203289
  have w774704 : (finrank ℚ F : ℝ) * w351061.ht X = L + S := by linarith
  have w546845 : L / (finrank ℚ F : ℝ) ≤ w351061.ht X := by
    rw [div_le_iff₀ w372449, mul_comm]; linarith
  have w842380 : (finrank ℚ F : ℝ) * (L / (finrank ℚ F : ℝ)) = L := by field_simp
  obtain ⟨c, w277847, w480822, w351557⟩ := w475662 F J w173942 (fun _ => Real.exp (L / (finrank ℚ F : ℝ)))
    (fun _ => Real.exp_pos _) (by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, w842380, w242677])
  obtain ⟨a, ha⟩ := w452859 c w277847
  have hcF : (c : F) ≠ 0 := by exact_mod_cast w480822
  have w890153 : 0 ≤ w627752 F + L / (finrank ℚ F : ℝ) := by
    have := w389707 (F := F); have := div_nonneg w262360 w372449.le; linarith
  have w064821 : w168457 c ≤ w627752 F + L / (finrank ℚ F : ℝ) := by
    refine w108212 c _ w890153 fun w => ?_
    rw [Real.exp_add]; exact w351557 w
  have w082541 : w168457 a ≤ B + (w627752 F + L / (finrank ℚ F : ℝ)) := by
    refine w108212 a _ (by linarith) fun w => ?_
    rw [ha, map_mul, Real.exp_add, Real.exp_add]
    exact mul_le_mul (hX w) (w351557 w) (w.1.nonneg _) (Real.exp_pos _).le
  have hac : (a : F) / c = X := by rw [ha, mul_div_assoc, div_self hcF, mul_one]
  have w392273 := w257526 F a c w480822
  rw [hac, hS] at w392273
  have w982629 := w642719 (Ideal.span {a, c}) (by
    intro h; rw [Ideal.span_eq_bot] at h; exact w480822 (h c (by simp)))
  have hneg : w168457 (-a) = w168457 a := (w170365 F a a).2.2.1
  have hsub : w168457 (c + -a) ≤ max (w168457 c) (w168457 (-a)) + 1 := (w170365 F c (-a)).2.1
  have w291209 : w370835 c ≤ (finrank ℚ F : ℝ) * w168457 c := ((w170365 F c c).2.2.2.2.2.1 w480822).2
  have w876337 := mul_le_mul_of_nonneg_left w064821 w372449.le
  rw [mul_add, w842380] at w876337
  refine ⟨a, c, w480822, ha, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]
    rw [hneg] at hsub
    have : max (w168457 c) (w168457 a) ≤ w351061.ht X + w627752 F + B := max_le (by linarith) (by linarith)
    linarith
  · rw [mul_sub]; linarith
  · linarith
