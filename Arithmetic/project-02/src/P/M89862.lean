import P.M21367
import P.M89165
import P.M31113
import P.M69347

open scoped BigOperators
noncomputable section
namespace w439130.Flat.One
open NumberField v896959 w439130.w906888 Module IsDedekindDomain

namespace w988227

variable {F : Type} [Field F] [NumberField F]

theorem w029867 (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) (k : ℕ) :
    z ∈ v.asIdeal ^ k ↔ k ≤ v121985 v z := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [← Ideal.dvd_span_singleton, v121985]
  exact (FiniteMultiplicity.of_prime_left (HeightOneSpectrum.prime v) hs).pow_dvd_iff_le_multiplicity

theorem v232594 (v : HeightOneSpectrum (𝓞 F)) {x z : 𝓞 F} (hx : x ≠ 0) (hz : z ≠ 0) :
    v121985 v (x * z) = v121985 v x + v121985 v z := by
  have hxz : x * z ≠ 0 := mul_ne_zero hx hz
  apply le_antisymm
  · by_contra h
    push_neg at h
    have h1 : x * z ∈ v.asIdeal ^ (v121985 v x + v121985 v z + 1) := (w029867 v hxz _).2 h
    have hx1 : x ∉ v.asIdeal ^ (v121985 v x + 1) := fun hm => by
      have := (w029867 v hx _).1 hm; omega
    have w922698 : z ∉ v.asIdeal ^ (v121985 v z + 1) := fun hm => by
      have := (w029867 v hz _).1 hm; omega
    have hp := HeightOneSpectrum.prime v
    rw [← Ideal.dvd_span_singleton, ← Ideal.span_singleton_mul_span_singleton] at h1
    have hxs : ¬ v.asIdeal ^ (v121985 v x + 1) ∣ Ideal.span {x} := fun hd => hx1 (Ideal.dvd_span_singleton.1 hd)
    have hzs : ¬ v.asIdeal ^ (v121985 v z + 1) ∣ Ideal.span {z} := fun hd => w922698 (Ideal.dvd_span_singleton.1 hd)
    have hxd : v.asIdeal ^ v121985 v x ∣ Ideal.span {x} := Ideal.dvd_span_singleton.2 ((w029867 v hx _).2 le_rfl)
    have w775185 : v.asIdeal ^ v121985 v z ∣ Ideal.span {z} := Ideal.dvd_span_singleton.2 ((w029867 v hz _).2 le_rfl)
    obtain ⟨A, hA⟩ := hxd
    obtain ⟨B, hB⟩ := w775185
    rw [hA, hB, show v121985 v x + v121985 v z + 1 = v121985 v x + v121985 v z + 1 from rfl] at h1
    have hA' : ¬ v.asIdeal ∣ A := fun hd => hxs (by rw [hA, pow_succ]; exact mul_dvd_mul_left _ hd)
    have hB' : ¬ v.asIdeal ∣ B := fun hd => hzs (by rw [hB, pow_succ]; exact mul_dvd_mul_left _ hd)
    have h2 : v.asIdeal ^ (v121985 v x + v121985 v z) * v.asIdeal ∣ v.asIdeal ^ (v121985 v x + v121985 v z) * (A * B) := by
      rw [← pow_succ]; convert h1 using 1; ring
    have w713276 : v.asIdeal ^ (v121985 v x + v121985 v z) ≠ 0 := pow_ne_zero _ (by rw [Ne, Ideal.zero_eq_bot]; exact v.ne_bot)
    have h3 := (mul_dvd_mul_iff_left w713276).1 h2
    rcases hp.dvd_or_dvd h3 with h4 | h4
    · exact hA' h4
    · exact hB' h4
  · rw [← w029867 v hxz, pow_add]
    exact Ideal.mul_mem_mul ((w029867 v hx _).2 le_rfl) ((w029867 v hz _).2 le_rfl)

theorem v182947 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (k : ℕ) : v121985 v (x ^ k) = k * v121985 v x := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    apply Nat.eq_zero_of_le_zero
    by_contra h
    have := (w029867 v one_ne_zero 1).2 (by omega)
    rw [pow_one] at this
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)
  | succ k ih => rw [pow_succ, v232594 v (pow_ne_zero _ hx) hx, ih]; ring

theorem w211205 (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) :
    ∃ c : 𝓞 F, c ∈ v.asIdeal ^ k ∧ c ∉ v.asIdeal ^ (k + 1) :=
  SetLike.exists_of_lt (Ideal.pow_right_strictAnti v.asIdeal v.ne_bot v.isPrime.ne_top (Nat.lt_succ_self k))

theorem w982640 (v : HeightOneSpectrum (𝓞 F)) {z c : 𝓞 F} {k : ℕ} (hz : z ≠ 0) (hc : c ∈ v.asIdeal ^ k)
    (hc' : c ∉ v.asIdeal ^ (k + 1)) (h : z - c ∈ v.asIdeal ^ (k + 1)) : v121985 v z = k := by
  have hle : v.asIdeal ^ (k + 1) ≤ v.asIdeal ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
  have h1 : z ∈ v.asIdeal ^ k := by
    have := Ideal.add_mem _ (hle h) hc
    rwa [sub_add_cancel] at this
  have h2 : z ∉ v.asIdeal ^ (k + 1) := fun hm => hc' (by
    have := Ideal.sub_mem _ hm h
    rwa [sub_sub_cancel] at this)
  have a1 := (w029867 v hz _).1 h1
  have a2 : ¬ k + 1 ≤ v121985 v z := fun hh => h2 ((w029867 v hz _).2 hh)
  omega

theorem w498107 (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) :
    v.asIdeal ^ v121985 v z ∣ Ideal.span {z} :=
  Ideal.dvd_span_singleton.2 ((w029867 v hz _).2 le_rfl)

theorem w424181 {v w : HeightOneSpectrum (𝓞 F)} (h : v ≠ w) (a b : ℕ) :
    IsCoprime (v.asIdeal ^ a) (w.asIdeal ^ b) := by
  apply IsCoprime.pow
  rw [Ideal.isCoprime_iff_sup_eq]
  exact Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal fun e => h (HeightOneSpectrum.ext e)

theorem w666935 (S : Finset (HeightOneSpectrum (𝓞 F))) (k : HeightOneSpectrum (𝓞 F) → ℕ) (J : Ideal (𝓞 F))
    (h : ∀ v ∈ S, v.asIdeal ^ k v ∣ J) : ∏ v ∈ S, v.asIdeal ^ k v ∣ J :=
  Finset.prod_dvd_of_coprime (fun v _ w _ hvw => w424181 hvw _ _) h

theorem w412685 {x z : 𝓞 F} (hx : x ≠ 0) (hz : z ≠ 0) (h : ∀ v, v121985 v x ≤ v121985 v z) : x ∣ z := by
  rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  have hs : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hfac := Ideal.finprod_heightOneSpectrum_pow_multiplicity hs
  by_cases hfin : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) =>
      v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {x})).Finite
  · rw [finprod_eq_prod _ hfin] at hfac
    rw [← hfac]
    exact w666935 _ (fun v => v121985 v x) _ fun v _ => Ideal.dvd_span_singleton.2 ((w029867 v hz _).2 (h v))
  · rw [finprod_of_infinite_mulSupport hfin] at hfac
    rw [← hfac]
    exact one_dvd _

theorem w614861 (w : InfinitePlace F) (x : F) : 0 ≤ w x := w.1.nonneg x

theorem w531268 (S : Finset (HeightOneSpectrum (𝓞 F))) {z : 𝓞 F} (hz : z ≠ 0) :
    ∑ v ∈ S, (v121985 v z : ℝ) * v296260 v ≤ Real.log (Ideal.absNorm (Ideal.span {z})) := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have w672845 := w666935 S (fun v => v121985 v z) _ fun v _ => w498107 v hz
  have hpos : 0 < Ideal.absNorm (Ideal.span {z}) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have hN := Nat.le_of_dvd hpos (map_dvd Ideal.absNorm w672845)
  rw [map_prod] at hN
  simp only [map_pow] at hN
  have w573381 : ∀ v : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm v.asIdeal := fun v => by
    exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  calc ∑ v ∈ S, (v121985 v z : ℝ) * v296260 v = Real.log (∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ v121985 v z) := by
        rw [Real.log_prod (fun v _ => (pow_pos (w573381 v) _).ne')]
        exact Finset.sum_congr rfl fun v _ => by rw [Real.log_pow, v296260]
    _ ≤ _ := Real.log_le_log (Finset.prod_pos fun v _ => pow_pos (w573381 v) _) (by exact_mod_cast hN)

theorem w815677 {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {z})) ≤ finrank ℚ F * w168457 z := by
  obtain ⟨-, h1, -, -, h2⟩ := w042895.v999155.w091134 F z z hz hz
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, h2]
  exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

theorem w915336 : w168457 (1 : 𝓞 F) = 0 := by simp [w168457, NumberField.house]

theorem w200685 (x : 𝓞 F) (k : ℕ) : w168457 (x ^ k) ≤ k * w168457 x := by
  induction k with
  | zero => simp [w915336]
  | succ k ih =>
    rw [pow_succ]
    have := (w439130.w906888.w042895.w732037 F (x ^ k) x).1
    push_cast
    linarith

theorem w881864 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x w.embedding

theorem w174658 (x : F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  unfold house
  rw [pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [NumberField.canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem w987430 {z : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ w : InfinitePlace F, w (z : F) ≤ B) :
    w168457 z ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le hB (w174658 _ B (by linarith) h))

theorem w031796 (w : InfinitePlace F) (z : 𝓞 F) : Real.posLog (w (z : F)) ≤ w168457 z := by
  rw [Real.posLog_eq_log_max_one (w614861 w _)]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl (w881864 w _))

theorem w246850 (x : ℝ) (k : ℕ) : Real.posLog (x ^ k) ≤ k * Real.posLog x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have := Real.posLog_mul (x := x ^ k) (y := x)
    push_cast
    linarith

theorem w041146 {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
  have h := InfinitePlace.prod_eq_abs_norm (z : F)
  have hq : ((Algebra.norm ℤ z : ℤ) : ℚ) = Algebra.norm ℚ (z : F) := Algebra.coe_norm_int z
  have hpos : ∀ w : InfinitePlace F, 0 < w (z : F) := fun w => w.pos_iff.mpr (by exact_mod_cast hz)
  have e : |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (z : F) ^ w.mult := by
    rw [h, ← hq]
    push_cast
    rfl
  rw [e, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

theorem w389960 (z : 𝓞 F) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (z : F)) ≤ finrank ℚ F * w168457 z := by
  calc _ ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * w168457 z :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (w031796 w z) (Nat.cast_nonneg _)
    _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast InfinitePlace.sum_mult_eq

theorem w010940 {z : 𝓞 F} (hz : z ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (z : F))⁻¹ ≤ finrank ℚ F * w168457 z := by
  have h1 : ∀ w : InfinitePlace F, Real.posLog (w (z : F))⁻¹ = Real.posLog (w (z : F)) - Real.log (w (z : F)) :=
    fun w => by have := Real.posLog_sub_posLog_inv (x := w (z : F)); linarith
  simp only [h1, mul_sub, Finset.sum_sub_distrib]
  have h2 : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
    rw [← w041146 hz]
    obtain ⟨h0, -, -, -, h3⟩ := w042895.v999155.w091134 F z z hz hz
    rw [h3]
    exact mul_nonneg (Nat.cast_nonneg _) h0
  linarith [w389960 z]

end w988227

open w988227 in
theorem w608503 : w988227 := by
  intro hP F _ _ x Δ θ a b r f S y hb hf hS
  have he1 : 1 ≤ f.e := by
    obtain ⟨j, _ | i⟩ := f
    · simp at hf
    · exact Nat.le_add_left 1 _
  have hw : f.v668546 = ![4, 8 * f.e + 9, 12 * f.e + 8] := by
    obtain ⟨j, _ | i⟩ := f
    · simp at hf
    · rfl
  set l : 𝓞 F := v532100 f.1 a b with hl
  have w308160 : l ≠ 0 := hb.eq.2 f.1
  obtain ⟨-, -, w647932, hθ⟩ := hb.mem
  have w458740 : w168457 l ≤ θ := hb.le.2 f.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set L := Real.log (3 * w640820 F) with w842274
  have hμ : 1 ≤ 3 * w640820 F := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have h2 : 1 ≤ Real.exp (w836812 F) := Real.one_le_exp (w904142 F)
    unfold w640820
    nlinarith
  have hL : 0 ≤ L := Real.log_nonneg hμ
  have hP0 : 0 ≤ w168457 Δ := w779849 Δ
  have w965683 : 0 ≤ θ := by linarith
  have w749115 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ v296260 v := fun v => Real.log_natCast_nonneg _
  have w604741 : ∑ v ∈ S, (y v : ℝ) * v296260 v ≤ finrank ℚ F * θ := by
    calc ∑ v ∈ S, (y v : ℝ) * v296260 v ≤ ∑ v ∈ S, (v121985 v l : ℝ) * v296260 v := by
          refine Finset.sum_le_sum fun v w573381 => mul_le_mul_of_nonneg_right ?_ (w749115 v)
          have h1 := (hS v w573381).2.2
          have h2 : y v ≤ f.e * y v := Nat.le_mul_of_pos_left _ he1
          exact_mod_cast h2.trans h1
      _ ≤ Real.log (Ideal.absNorm (Ideal.span {l})) := w531268 S w308160
      _ ≤ finrank ℚ F * w168457 l := w815677 w308160
      _ ≤ finrank ℚ F * θ := mul_le_mul_of_nonneg_left w458740 hd.le
  choose c hc using fun (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) => w211205 v k
  have w408070 : Ideal.span {Δ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨Y, w597482, w052208, w756857, w082042⟩ := hP F S (fun v => c v (y v)) (fun v => y v + 1) (Ideal.span {Δ}) 0
      (2 * θ + w168457 Δ) w408070 (by
        have h1 : ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * v296260 v ≤ 2 * ∑ v ∈ S, (y v : ℝ) * v296260 v := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v w573381 => ?_
          have : (1 : ℝ) ≤ y v := by exact_mod_cast (hS v w573381).1
          push_cast
          nlinarith [w749115 v]
        have h2 := w815677 w647932
        simp only [map_zero, Real.posLog_zero, mul_zero, Finset.sum_const_zero, add_zero]
        nlinarith)
  have w327811 : ∀ v ∈ S, v121985 v Y = y v := fun v w573381 =>
    w982640 v w597482 (hc v (y v)).1 (hc v (y v)).2 (w052208 v w573381)
  have w651264 : w168457 Y ≤ L + (2 * θ + w168457 Δ) := by
    have hB : 1 ≤ 3 * w640820 F * Real.exp (2 * θ + w168457 Δ) := by
      have := Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * θ + w168457 Δ)
      nlinarith
    have := w987430 hB fun w => by
      have h := w082042 w
      simp only [map_zero, max_eq_left (zero_le_one' ℝ), mul_one] at h
      exact h
    rwa [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at this
  have w343434 : Δ ∣ Y := w412685 w647932 w597482 fun v => by
    by_cases w573381 : v ∈ S
    · rw [w327811 v w573381]; exact (hS v w573381).2.1
    · exact (w029867 v w597482 _).1 (w756857 v w573381 _ (w498107 v w647932))
  have w753427 : Y ^ f.e ≠ 0 := pow_ne_zero _ w597482
  have w893069 : Δ * Y ^ f.e ≠ 0 := mul_ne_zero w647932 w753427
  have w929447 : (Y : F) ≠ 0 := by exact_mod_cast w597482
  set η : F := (l : F) / (Y : F) ^ f.e with hη
  set ν : ℝ := 3 * θ + w168457 Δ + 2 * f.e * w168457 Y with hν
  have w094650 : Ideal.span {Δ * Y ^ f.e} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have w485673 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w η) ≤
      finrank ℚ F * w168457 l + f.e * (finrank ℚ F * w168457 Y) := by
    have h1 : ∀ w : InfinitePlace F,
        Real.posLog (w η) ≤ Real.posLog (w (l : F)) + f.e * Real.posLog (w (Y : F))⁻¹ := fun w => by
      rw [hη, map_div₀, map_pow, div_eq_mul_inv, ← inv_pow]
      have := w246850 (w (Y : F))⁻¹ f.e
      have := Real.posLog_mul (x := w (l : F)) (y := (w (Y : F))⁻¹ ^ f.e)
      linarith
    have hi : (0 : ℝ) ≤ f.e := Nat.cast_nonneg _
    calc _ ≤ ∑ w : InfinitePlace F, ((w.mult : ℝ) * Real.posLog (w (l : F)) +
          f.e * ((w.mult : ℝ) * Real.posLog (w (Y : F))⁻¹)) := Finset.sum_le_sum fun w _ => by
            have := mul_le_mul_of_nonneg_left (h1 w) (Nat.cast_nonneg (α := ℝ) w.mult)
            linarith
      _ = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (l : F)) +
          f.e * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (Y : F))⁻¹ := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by
            have := w389960 l
            have := mul_le_mul_of_nonneg_left (w010940 w597482) hi
            linarith
  obtain ⟨n, w143865, hnS, w748001, w867565⟩ := hP F S (fun v => c v (v121985 v Δ)) (fun v => v121985 v Δ + 1)
      (Ideal.span {Δ * Y ^ f.e}) η ν w094650 (by
        have h1 : ∑ v ∈ S, ((v121985 v Δ + 1 : ℕ) : ℝ) * v296260 v ≤ 2 * ∑ v ∈ S, (y v : ℝ) * v296260 v := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v w573381 => ?_
          have h1 : (1 : ℝ) ≤ y v := by exact_mod_cast (hS v w573381).1
          have h2 : (v121985 v Δ : ℝ) ≤ y v := by exact_mod_cast (hS v w573381).2.1
          push_cast
          nlinarith [w749115 v]
        have h2 := w815677 w893069
        have h3 : w168457 (Δ * Y ^ f.e) ≤ w168457 Δ + f.e * w168457 Y := by
          have := (w439130.w906888.w042895.w732037 F Δ (Y ^ f.e)).1
          have := w200685 Y f.e
          linarith
        have h4 := mul_le_mul_of_nonneg_left h3 hd.le
        have h5 := mul_le_mul_of_nonneg_left w458740 hd.le
        rw [hν]
        nlinarith)
  have w854490 : ∀ v ∈ S, v121985 v n = v121985 v Δ := fun v w573381 =>
    w982640 v w143865 (hc v (v121985 v Δ)).1 (hc v (v121985 v Δ)).2 (hnS v w573381)
  have w096162 : ∀ v ∉ S, v121985 v Δ + f.e * v121985 v Y ≤ v121985 v n := fun v w573381 => by
    have := (w029867 v w143865 _).1 (w748001 v w573381 _ (w498107 v w893069))
    rwa [v232594 v w647932 w753427, v182947 v w597482] at this
  have w157548 : Y ^ f.e ∣ n * l := w412685 w753427 (mul_ne_zero w143865 w308160) fun v => by
    rw [v182947 v w597482, v232594 v w143865 w308160]
    by_cases w573381 : v ∈ S
    · rw [w327811 v w573381]
      have := (hS v w573381).2.2
      generalize f.e * y v = P at *
      omega
    · have := w096162 v w573381
      generalize f.e * v121985 v Y = P at *
      omega
  obtain ⟨E, hE⟩ := w157548
  have w076856 : E ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hE
    exact mul_ne_zero w143865 w308160 hE
  have w672451 : ∀ v, v121985 v n + v121985 v l = f.e * v121985 v Y + v121985 v E := fun v => by
    have := congrArg (v121985 v) hE
    rwa [v232594 v w143865 w308160, v232594 v w753427 w076856, v182947 v w597482] at this
  have w788560 : Δ ∣ E := w412685 w647932 w076856 fun v => by
    have h1 := w672451 v
    by_cases w573381 : v ∈ S
    · rw [w854490 v w573381, w327811 v w573381] at h1
      have := (hS v w573381).2.2
      generalize f.e * y v = P at *
      omega
    · have := w096162 v w573381
      generalize f.e * v121985 v Y = P at *
      omega
  have w875529 : Δ ∣ n := w412685 w647932 w143865 fun v => by
    by_cases w573381 : v ∈ S
    · rw [w854490 v w573381]
    · have := w096162 v w573381
      omega
  have hB : 1 ≤ 3 * w640820 F * Real.exp ν := by
    have : 0 ≤ ν := by
      rw [hν]
      have := w779849 Y
      positivity
    have := Real.one_le_exp this
    nlinarith
  have w837082 : Real.log (3 * w640820 F * Real.exp ν) = L + ν := by
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  have hnle : w168457 n ≤ L + ν := by
    rw [← w837082]
    exact w987430 hB fun w =>
      le_trans (le_mul_of_one_le_right (w614861 w _) (le_max_left _ _)) (w867565 w)
  have hEF : (E : F) = (n : F) * η := by
    have h : ((n * l : 𝓞 F) : F) = ((Y ^ f.e * E : 𝓞 F) : F) := by rw [hE]
    push_cast at h
    rw [hη, mul_div_assoc', eq_div_iff (pow_ne_zero _ w929447), h]
    ring
  have w525367 : w168457 E ≤ L + ν := by
    rw [← w837082]
    refine w987430 hB fun w => le_trans ?_ (w867565 w)
    rw [hEF, map_mul]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (w614861 w _)
  have w802658 : (0 : ℝ) ≤ f.e := Nat.cast_nonneg _
  have w728137 : (f.e : ℝ) * w168457 Y ≤ f.e * (L + 2 * θ + w168457 Δ) := mul_le_mul_of_nonneg_left (by linarith) w802658
  have w836655 : (f.e : ℝ) * (L + w168457 Δ) ≤ f.e * (θ / 32) := mul_le_mul_of_nonneg_left (by linarith) w802658
  have w607736 : 0 ≤ (f.e : ℝ) * θ := mul_nonneg w802658 w965683
  have hν' : L + ν ≤ (8 * f.e + 9) * θ := by rw [hν]; nlinarith
  refine ⟨![Y, E, n], ?_, fun v w573381 => ⟨w327811 v w573381, w854490 v w573381⟩⟩
  unfold w813601
  refine ⟨fun k => ?_, ?_⟩
  · rw [hw]
    fin_cases k
    · show Y ≠ 0 ∧ Δ ∣ Y ∧ w168457 Y ≤ ((4 : ℕ) : ℝ) * θ
      refine ⟨w597482, w343434, ?_⟩
      push_cast
      linarith
    · show E ≠ 0 ∧ Δ ∣ E ∧ w168457 E ≤ ((8 * f.e + 9 : ℕ) : ℝ) * θ
      refine ⟨w076856, w788560, ?_⟩
      push_cast
      linarith
    · show n ≠ 0 ∧ Δ ∣ n ∧ w168457 n ≤ ((12 * f.e + 8 : ℕ) : ℝ) * θ
      refine ⟨w143865, w875529, ?_⟩
      push_cast
      nlinarith
  · show n * v532100 f.1 a b = Y ^ f.e * E
    exact hE

end w439130.Flat.One
