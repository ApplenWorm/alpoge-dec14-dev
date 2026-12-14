import P.M21367
import P.M44107
import P.M52525
import P.M31113
import P.M12761
import P.M91635

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace w439130.Flat.One
open NumberField v896959 w439130.w906888 Module IsDedekindDomain

namespace v304901

variable {F : Type} [Field F] [NumberField F]

private theorem w881864 (v : InfinitePlace F) (x : F) : v x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]; exact norm_embedding_le_house x _

private theorem w220405 {x : F} {B : ℝ} (h : ∀ v : InfinitePlace F, v x ≤ B) :
    house x ≤ B := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h (InfinitePlace.mk φ)

private theorem w987430 {x : 𝓞 F} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp c) : w168457 x ≤ c := by
  unfold w168457
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hc) (w220405 h)

omit [NumberField F] in
private theorem w315742 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

omit [NumberField F] in
private theorem w614861 (v : InfinitePlace F) (x : F) : 0 ≤ v x :=
  (norm_nonneg _).trans_eq (InfinitePlace.norm_embedding_eq v x)

omit [NumberField F] in
private theorem w489629 (v : InfinitePlace F) (x y : F) : v (x - y) ≤ v x + v y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    map_sub]
  exact norm_sub_le _ _

omit [NumberField F] in
private theorem w609439 (v : InfinitePlace F) (x : F) : v (2 * x) = 2 * v x := by
  rw [map_mul]
  congr 1
  rw [← InfinitePlace.norm_embedding_eq, map_ofNat]
  norm_num

private theorem w898435 : (12 : ℝ) ≤ Real.exp 5 := by
  have h := Real.add_one_le_exp (5 / 2 : ℝ)
  have e : Real.exp 5 = Real.exp (5 / 2) * Real.exp (5 / 2) := by rw [← Real.exp_add]; norm_num
  nlinarith

private theorem w095286 (hB : w890842) {c : 𝓞 F} (hc : c ≠ 0) (T : InfinitePlace F → ℝ)
    (hT : ∀ v, 0 < T v)
    (hsum : finrank ℚ F * (Real.log (3 * w640820 F) + w370835 c) ≤ ∑ v, (v.mult : ℝ) * Real.log (T v)) :
    ∃ u : 𝓞 F, c ∣ u ∧ u ≠ 0 ∧ ∀ v : InfinitePlace F, T v / 3 ≤ v (u : F) ∧ v (u : F) ≤ T v := by
  have hμ : 0 < w640820 F := by linarith [(w439130.w906888.w042895.v999155.w570291 F).2.1]
  have h3μ : (0 : ℝ) < 3 * w640820 F := by positivity
  set N : InfinitePlace F → ℝ := fun v => T v / (3 * w640820 F) with w902749
  have hN : ∀ v, 0 < N v := fun v => div_pos (hT v) h3μ
  have w098827 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : Ideal.span {c} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hnorm : ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) = Real.exp (finrank ℚ F * w370835 c) := by
    have hpos : (0 : ℝ) < |((Algebra.norm ℤ c : ℤ) : ℝ)| :=
      abs_pos.2 (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hc)
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs,
      ← w439130.w906888.w042895.v999155.w226634.v934052 c hc, Real.exp_log hpos]
  have w728137 : ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    have h1 : ∏ w, N w ^ w.mult = Real.exp (∑ w, (w.mult : ℝ) * Real.log (N w)) := by
      rw [Real.exp_sum]; refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul, Real.exp_log (hN w)]
    have h2 : ∑ w, (w.mult : ℝ) * Real.log (N w) =
        ∑ w, (w.mult : ℝ) * Real.log (T w) - finrank ℚ F * Real.log (3 * w640820 F) := by
      simp only [w902749, Real.log_div (hT _).ne' h3μ.ne', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w098827]
    rw [hnorm, h1, h2]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨u, hu, hw⟩ := hB F ((Ideal.span {c} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) N
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) hN
    (by rw [FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]; exact w728137)
  obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hb : ∀ v : InfinitePlace F, T v / 3 ≤ v (y : F) ∧ v (y : F) ≤ T v := by
    intro v
    have w573381 := hw v
    have e1 : w640820 F * N v = T v / 3 := by simp only [w902749]; field_simp
    have e2 : 3 * w640820 F * N v = T v := by simp only [w902749]; field_simp
    exact ⟨e1 ▸ w573381.1, e2 ▸ w573381.2⟩
  refine ⟨y, Ideal.mem_span_singleton.1 hy, ?_, hb⟩
  rintro rfl
  have v0 := (hb (Classical.arbitrary (InfinitePlace F))).1
  simp at v0
  linarith [hT (Classical.arbitrary (InfinitePlace F))]

end v304901

open v304901 in
theorem w133114 : w769395 := by
  intro hB F _ _ x Δ ν hx0 hx1 hΔ hν w251070
  have hP : w439130.w000119.w730886 := w439130.w000119.w659480 w439130.F.w558565
  have hC := w439130.w906888.w042895.v999155.w570291
  have hμ : 2 ≤ w640820 F := (hC F).2.1
  have h3μ : (0 : ℝ) < 3 * w640820 F := by linarith
  have w098827 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h2 : (2 : 𝓞 F) ≠ 0 := fun h0 => two_ne_zero (α := F) (by exact_mod_cast congrArg (fun z : 𝓞 F => (z : F)) h0)
  have w009678 : ((2 : 𝓞 F) : F) = 2 := by norm_cast
  obtain ⟨p, q, w190203, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hq : q ≠ 0 := nonZeroDivisors.ne_zero w190203
  have hxe : x = (p : F) / q := hx.symm
  subst hxe
  have hQ : (q : F) ≠ 0 := by exact_mod_cast hq
  have hp : p ≠ 0 := by rintro rfl; apply hx0; simp
  obtain ⟨p₁, q₁, hq₁, hpq, hM, -⟩ := w439130.w906888.w042895.v999155.w940410 hB hP hC F p q hq
  have w122317 : (p₁ : F) * q = q₁ * p := by exact_mod_cast hpq
  have hQ₁ : (q₁ : F) ≠ 0 := by exact_mod_cast hq₁
  have hp₁ : p₁ ≠ 0 := by
    rintro rfl
    apply hp
    have : q₁ * p = 0 := by rw [← hpq]; ring
    exact (mul_eq_zero.1 this).resolve_left hq₁
  have hxF : (p : F) / q = (p₁ : F) / q₁ := by
    rw [div_eq_div_iff hQ hQ₁]; linear_combination -w122317
  have w512399 : q₁ - p₁ ≠ 0 := by
    intro h0
    apply hx1
    have e : (p₁ : F) = q₁ := by rw [sub_eq_zero] at h0; exact_mod_cast h0.symm
    rw [hxF, e, div_self hQ₁]
  set h := w351061.ht ((p : F) / q) with hh
  have w767044 : 0 ≤ h := by rw [hh]; unfold w351061.ht; positivity
  have w276167 : 0 ≤ Real.log (3 * w640820 F) := Real.log_nonneg (by linarith)
  have w443393 : 0 ≤ w168457 Δ := Real.log_nonneg (le_max_left _ _)
  have w221587 : 0 ≤ ν := by linarith
  set θ := h + ν with hθ
  have w965683 : 0 ≤ θ := by linarith
  obtain ⟨M, w357003⟩ : ∃ M : InfinitePlace F → ℝ, M = fun w => max (w (p₁ : F)) (w (q₁ : F)) := ⟨_, rfl⟩
  have w775561 : ∀ w, M w = max (w (p₁ : F)) (w (q₁ : F)) := fun w => by rw [w357003]
  have w646646 : ∀ w, 0 < M w := fun w => by rw [w775561]; exact lt_max_of_lt_right (w315742 hq₁ w)
  have hP₁ : ∀ w, w (p₁ : F) ≤ M w := fun w => by rw [w775561]; exact le_max_left _ _
  have w462997 : ∀ w, w (q₁ : F) ≤ M w := fun w => by rw [w775561]; exact le_max_right _ _
  have hM3 : ∀ w, M w ≤ 3 * w640820 F * Real.exp h := fun w => by rw [w775561]; exact (hM w).2
  have w358689 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w) ≤
      finrank ℚ F * (Real.log (3 * w640820 F) + h) := by
    rw [← w098827, Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have e : Real.log (3 * w640820 F) + h = Real.log (3 * w640820 F * Real.exp h) := by
      rw [Real.log_mul h3μ.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [e]
    exact Real.log_le_log (w646646 w) (hM3 w)
  have w262005 := w439130.w906888.w042895.v999155.w091134 F Δ Δ hΔ hΔ
  have h4 : Real.log 4 ≤ 2 * Real.log (3 * w640820 F) := by
    have := Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ (3 * w640820 F) ^ 2 by nlinarith)
    rw [Real.log_pow] at this; push_cast at this; linarith
  obtain ⟨u, w818384, hu0, w108786⟩ := w095286 hB hΔ (fun w => Real.exp θ / (4 * M w))
      (fun w => div_pos (Real.exp_pos _) (by linarith [w646646 w])) (by
    have e : ∀ w : InfinitePlace F, (w.mult : ℝ) * Real.log (Real.exp θ / (4 * M w)) =
        (w.mult : ℝ) * (θ - Real.log 4) - (w.mult : ℝ) * Real.log (M w) := fun w => by
      rw [Real.log_div (Real.exp_pos _).ne' (by linarith [w646646 w]), Real.log_exp,
        Real.log_mul (by norm_num) (w646646 w).ne']; ring
    rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_sub_distrib, ← Finset.sum_mul, w098827]
    have w660186 : (Real.log (3 * w640820 F) + w370835 Δ) + (Real.log (3 * w640820 F) + h) ≤
        θ - Real.log 4 := by linarith [w262005.2.1]
    nlinarith [mul_le_mul_of_nonneg_left w660186 hd.le])
  have w740289 : ∀ (w : InfinitePlace F) (z : 𝓞 F), w (z : F) ≤ 4 * M w →
      w ((u * z : 𝓞 F) : F) ≤ Real.exp θ := by
    intro w z hz
    have e : ((u * z : 𝓞 F) : F) = (u : F) * z := by norm_cast
    rw [e, map_mul]
    calc w (u : F) * w (z : F) ≤ (Real.exp θ / (4 * M w)) * (4 * M w) :=
          mul_le_mul (w108786 w).2 hz (w614861 w _) (by have := w646646 w; positivity)
      _ = Real.exp θ := div_mul_cancel₀ _ (mul_pos four_pos (w646646 w)).ne'
  have hbq : ∀ w : InfinitePlace F, w ((q₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by linarith [w462997 w, w646646 w]
  have w172492 : ∀ w : InfinitePlace F, w ((2 * p₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * p₁ : 𝓞 F) : F) = 2 * (p₁ : F) := by rw [← w009678]; norm_cast
    rw [e, w609439]; linarith [hP₁ w, w646646 w]
  have w546951 : ∀ w : InfinitePlace F, w ((2 * q₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * q₁ : 𝓞 F) : F) = 2 * (q₁ : F) := by rw [← w009678]; norm_cast
    rw [e, w609439]; linarith [w462997 w, w646646 w]
  have w936983 : ∀ w : InfinitePlace F, w ((2 * (q₁ - p₁) : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * (q₁ - p₁) : 𝓞 F) : F) = 2 * ((q₁ : F) - p₁) := by rw [← w009678]; norm_cast
    rw [e, w609439]; linarith [w462997 w, hP₁ w, w489629 w (q₁ : F) (p₁ : F)]
  have hba : ∀ w : InfinitePlace F, w ((q₁ - 2 * p₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((q₁ - 2 * p₁ : 𝓞 F) : F) = (q₁ : F) - 2 * p₁ := by rw [← w009678]; norm_cast
    rw [e]
    have := w489629 w (q₁ : F) (2 * p₁)
    rw [w609439] at this
    linarith [w462997 w, hP₁ w, w646646 w]
  have w706694 : ∀ j : Fin 3, v532100 j (u * (q₁ - 2 * p₁)) (u * q₁) =
      ![u * q₁, u * (2 * p₁), u * (2 * (q₁ - p₁))] j := by
    intro j; fin_cases j <;> simp [v532100, v485831] <;> ring
  refine ⟨u * (q₁ - 2 * p₁), u * q₁, ⟨⟨?_, ?_⟩, ⟨dvd_mul_of_dvd_left w818384 _, dvd_mul_of_dvd_left w818384 _, hΔ, ?_⟩,
    ⟨w987430 w965683 fun w => w740289 w _ (hba w), ?_⟩, ?_⟩, ?_⟩
  · have e1 : ((u * q₁ - u * (q₁ - 2 * p₁) : 𝓞 F) : F) = 2 * ((u : F) * p₁) := by rw [← w009678]; norm_cast; ring
    have e2 : ((u * q₁ : 𝓞 F) : F) = (u : F) * q₁ := by norm_cast
    rw [hxF, e1, e2]; field_simp
  · intro j; rw [w706694 j]; fin_cases j
    exacts [mul_ne_zero hu0 hq₁, mul_ne_zero hu0 (mul_ne_zero h2 hp₁), mul_ne_zero hu0 (mul_ne_zero h2 w512399)]
  · linarith
  · intro j; rw [w706694 j]; fin_cases j
    exacts [w987430 w965683 fun w => w740289 w _ (hbq w), w987430 w965683 fun w => w740289 w _ (w172492 w),
      w987430 w965683 fun w => w740289 w _ (w936983 w)]
  · intro w
    have w986238 : ((u * (q₁ - 2 * p₁) : 𝓞 F) : F) = (u : F) * ((q₁ : F) - 2 * p₁) := by rw [← w009678]; norm_cast
    have w779527 : ((u * q₁ : 𝓞 F) : F) = (u : F) * q₁ := by norm_cast
    rw [w986238, w779527, map_mul, map_mul, ← mul_max_of_nonneg _ _ (w614861 w _)]
    have w006910 : M w ≤ max (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F)) := by
      rw [w775561]
      refine max_le ?_ (le_max_right _ _)
      have h1 := w489629 w (q₁ : F) ((q₁ : F) - 2 * p₁)
      rw [sub_sub_cancel, w609439] at h1
      linarith [le_max_left (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F)),
        le_max_right (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F))]
    have w966373 := (w646646 w).ne'
    have w800715 : Real.exp θ / 12 ≤ w (u : F) * M w := by
      calc Real.exp θ / 12 = Real.exp θ / (4 * M w) / 3 * M w := by field_simp; ring
        _ ≤ w (u : F) * M w := mul_le_mul_of_nonneg_right (w108786 w).1 (w646646 w).le
    calc Real.exp (θ - 5) = Real.exp θ / Real.exp 5 := Real.exp_sub _ _
      _ ≤ Real.exp θ / 12 := div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) w898435
      _ ≤ w (u : F) * M w := w800715
      _ ≤ _ := mul_le_mul_of_nonneg_left w006910 (w614861 w _)
  · have w966046 : u * (2 * q₁) ≠ 0 := mul_ne_zero hu0 (mul_ne_zero h2 hq₁)
    have w815212 : Ideal.span {u * (2 * p₁), u * (2 * q₁)} ≤ Ideal.span {u * (q₁ - 2 * p₁), u * q₁} := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ideal.mem_span_pair.2 ⟨-1, 1, by ring⟩, Ideal.mem_span_pair.2 ⟨0, 2, by ring⟩⟩
    have w281186 : 0 < Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) := by
      exact_mod_cast w439130.w906888.w042895.v999155.w668278.w308159 w966046
    have w729679 : (Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) : ℝ) ≤
        Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) := by
      exact_mod_cast Nat.le_of_dvd w281186 (Ideal.absNorm_dvd_absNorm_of_le w815212)
    have hpos : (0 : ℝ) < Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) :=
      w439130.w906888.w042895.v999155.w668278.w308159 (mul_ne_zero hu0 hq₁)
    have key := hP F (u * (2 * p₁)) (u * (2 * q₁)) w966046
    have w775088 : ((u * (2 * p₁) : 𝓞 F) : F) / ((u * (2 * q₁) : 𝓞 F) : F) = (p : F) / q := by
      have e1 : ((u * (2 * p₁) : 𝓞 F) : F) = (u : F) * (2 * p₁) := by rw [← w009678]; norm_cast
      have e2 : ((u * (2 * q₁) : 𝓞 F) : F) = (u : F) * (2 * q₁) := by rw [← w009678]; norm_cast
      rw [div_eq_div_iff (by exact_mod_cast w966046) hQ, e1, e2]; linear_combination (2 * (u : F)) * w122317
    rw [w775088, ← hh] at key
    have hmax : ∀ w : InfinitePlace F,
        Real.log (max (w ((u * (2 * p₁) : 𝓞 F) : F)) (w ((u * (2 * q₁) : 𝓞 F) : F))) ≤ θ := by
      intro w
      rw [Real.log_le_iff_le_exp (lt_max_of_lt_right (w315742 w966046 w))]
      exact max_le (w740289 w _ (w172492 w)) (w740289 w _ (w546951 w))
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) *
        Real.log (max (w ((u * (2 * p₁) : 𝓞 F) : F)) (w ((u * (2 * q₁) : 𝓞 F) : F))) ≤ finrank ℚ F * θ := by
      rw [← w098827, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hmax w) (Nat.cast_nonneg _)
    have w644369 : finrank ℚ F * θ = finrank ℚ F * h + finrank ℚ F * ν := by rw [hθ]; ring
    calc Real.log (Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) : ℝ)
        ≤ Real.log (Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) : ℝ) := Real.log_le_log hpos w729679
      _ ≤ finrank ℚ F * (ν + 1) := by nlinarith

end w439130.Flat.One
