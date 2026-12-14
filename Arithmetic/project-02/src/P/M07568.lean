import P.M21367
import P.M31113
import P.M52525

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace w439130.Flat.One
open NumberField v896959 w439130.w906888 Module IsDedekindDomain

namespace w217262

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

private theorem w188760 {x : 𝓞 F} {c : ℝ} (h : w168457 x ≤ c) (v : InfinitePlace F) :
    v (x : F) ≤ Real.exp c := by
  unfold w168457 at h
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)] at h
  exact (w881864 v _).trans ((le_max_right _ _).trans h)

omit [NumberField F] in
private theorem w315742 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

private theorem w070506 {x : 𝓞 F} (hx : x ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, Real.log (v (x : F)) ≤ c) : w168457 x ≤ c := by
  unfold w168457
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hc)
    (w220405 fun v => (Real.log_le_iff_le_exp (w315742 hx v)).1 (h v))

private theorem w719416 {z s : ℝ} (hz : 0 < z) (h : Real.exp s / 3 ≤ z ∧ z ≤ Real.exp s) :
    s - Real.log 3 ≤ Real.log z ∧ Real.log z ≤ s := by
  constructor
  · rw [Real.le_log_iff_exp_le hz, Real.exp_sub, Real.exp_log (by norm_num)]; exact h.1
  · rw [Real.log_le_iff_le_exp hz]; exact h.2

omit [NumberField F] in
private theorem w670286 (v : InfinitePlace F) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (v ((x * y : 𝓞 F) : F)) = Real.log (v (x : F)) + Real.log (v (y : F)) := by
  have e : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := by norm_cast
  rw [e, map_mul, Real.log_mul (w315742 hx v).ne' (w315742 hy v).ne']

omit [NumberField F] in
private theorem w670916 (v : InfinitePlace F) (x : 𝓞 F) (n : ℕ) :
    Real.log (v ((x ^ n : 𝓞 F) : F)) = n * Real.log (v (x : F)) := by
  have e : ((x ^ n : 𝓞 F) : F) = (x : F) ^ n := by norm_cast
  rw [e, map_pow, Real.log_pow]

private theorem w130868 {l : 𝓞 F} (hl : l ≠ 0) :
    0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) := by
  have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) =
      Real.log (∏ v : InfinitePlace F, v (l : F) ^ v.mult) := by
    rw [Real.log_prod (fun v _ => pow_ne_zero _ (w315742 hl v).ne')]
    exact Finset.sum_congr rfl fun v _ => (Real.log_pow _ _).symm
  have hn : (1 : ℤ) ≤ |Algebra.norm ℤ l| := Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hl)
  have hn' : (1 : ℝ) ≤ |((Algebra.norm ℚ (l : F) : ℚ) : ℝ)| := by
    rw [← Algebra.coe_norm_int]; exact_mod_cast hn
  rw [e, InfinitePlace.prod_eq_abs_norm]
  exact Real.log_nonneg (by push_cast; exact hn')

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

private theorem w016582 : Real.log 3 ≤ 4 / 3 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  have h2 := Real.log_two_lt_d9
  have e : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith

end w217262

open w217262 in
theorem w833554 : w686136 := by
  intro hB F _ _ x Δ θ a b r j hr hθ hb
  obtain ⟨⟨-, w308160⟩, ⟨-, -, hΔ, w001882⟩, ⟨-, hll⟩, -⟩ := hb
  have hl : v532100 j a b ≠ 0 := w308160 j
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hμ : 2 ≤ w640820 F := (w439130.w906888.w042895.v999155.w570291 F).2.1
  have w276167 : 0 ≤ Real.log (3 * w640820 F) := Real.log_nonneg (by linarith)
  have w443393 : 0 ≤ w168457 Δ := Real.log_nonneg (le_max_left _ _)
  have w965683 : 0 ≤ θ := by linarith
  have hL : ∀ v : InfinitePlace F, Real.log (v ((v532100 j a b : 𝓞 F) : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (w315742 hl v)).2 (w188760 (hll j) v)
  have w168498 := w130868 hl
  have w098827 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w262005 := w439130.w906888.w042895.v999155.w091134 F Δ Δ hΔ hΔ
  have w491648 : Real.log 3 ≤ 4 / 3 := w016582
  have w220168 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set s : InfinitePlace F → ℝ := fun v => (((r : ℝ) - 1) * θ + Real.log (v ((v532100 j a b : 𝓞 F) : F))) / r
    with hs
  have hrs : ∀ v : InfinitePlace F, (r : ℝ) * s v = ((r : ℝ) - 1) * θ + Real.log (v ((v532100 j a b : 𝓞 F) : F)) := fun v => by
    simp only [hs]; field_simp
  have w743125 : ∀ v : InfinitePlace F, s v ≤ θ := fun v => by
    have := hrs v; have := hL v; nlinarith
  obtain ⟨Y, w343434, w597482, w099323⟩ := w095286 hB hΔ (fun v => Real.exp (s v)) (fun v => Real.exp_pos _) (by
    simp only [Real.log_exp]
    have e : ∀ v : InfinitePlace F, (v.mult : ℝ) * s v =
        ((v.mult : ℝ) * (((r : ℝ) - 1) * θ) + (v.mult : ℝ) * Real.log (v ((v532100 j a b : 𝓞 F) : F))) / r :=
      fun v => by simp only [hs]; ring
    rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, w098827,
      le_div_iff₀ (by linarith)]
    have hX : Real.log (3 * w640820 F) + w370835 Δ ≤ θ / 32 := by linarith [w262005.2.1]
    have h1 : (Real.log (3 * w640820 F) + w370835 Δ) * r ≤ ((r : ℝ) - 1) * θ := by
      nlinarith [mul_nonneg (sub_nonneg.2 hX) (by linarith : (0 : ℝ) ≤ r),
        mul_nonneg w965683 (by linarith : (0 : ℝ) ≤ 31 * r / 32 - 1)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hd.le])
  have w802919 : ∀ v : InfinitePlace F, s v - Real.log 3 ≤ Real.log (v (Y : F)) ∧ Real.log (v (Y : F)) ≤ s v :=
    fun v => w719416 (w315742 w597482 v) (w099323 v)
  have w922070 : w168457 Y ≤ θ := w070506 w597482 w965683 fun v => (w802919 v).2.trans (w743125 v)
  have hc0 : Δ * Y ^ r ≠ 0 := mul_ne_zero hΔ (pow_ne_zero _ w597482)
  have w381300 := w439130.w906888.w042895.v999155.w091134 F Δ (Y ^ r) hΔ (pow_ne_zero _ w597482)
  have w988195 := w439130.w906888.w042895.v999155.w091134 F Y Y w597482 w597482
  obtain ⟨n, w621878, w143865, hnb⟩ := w095286 hB hc0
    (fun _ => Real.exp (((r : ℝ) + 1) * θ - r * Real.log 3)) (fun _ => Real.exp_pos _) (by
      simp only [Real.log_exp, ← Finset.sum_mul, w098827]
      rw [w381300.2.2.1, w988195.2.2.2.1 r]
      have h2 : (r : ℝ) * Real.log 3 ≤ r * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h3 : (r : ℝ) * w370835 Y ≤ r * θ := mul_le_mul_of_nonneg_left (w988195.2.1.trans w922070) (by linarith)
      have w660186 : Real.log (3 * w640820 F) + (w370835 Δ + r * w370835 Y) ≤
          ((r : ℝ) + 1) * θ - r * Real.log 3 := by linarith [w262005.2.1]
      exact mul_le_mul_of_nonneg_left w660186 hd.le)
  have w998374 : ∀ v : InfinitePlace F, ((r : ℝ) + 1) * θ - r * Real.log 3 - Real.log 3 ≤ Real.log (v (n : F)) ∧
      Real.log (v (n : F)) ≤ ((r : ℝ) + 1) * θ - r * Real.log 3 :=
    fun v => w719416 (w315742 w143865 v) (hnb v)
  obtain ⟨ε, rfl⟩ := w621878
  have hε0 : ε ≠ 0 := right_ne_zero_of_mul w143865
  set E : 𝓞 F := Δ * ε * v532100 j a b with hE
  have w076856 : E ≠ 0 := mul_ne_zero (mul_ne_zero hΔ hε0) hl
  have hrel : Δ * Y ^ r * ε * v532100 j a b = Y ^ r * E := by rw [hE]; ring
  have w741805 : ∀ v : InfinitePlace F, Real.log (v (E : F)) ≤ 2 * θ := by
    intro v
    have h := congrArg (fun z : 𝓞 F => Real.log (v (z : F))) hrel
    rw [w670286 v w143865 hl, w670286 v (pow_ne_zero _ w597482) w076856, w670916] at h
    have h4 := mul_le_mul_of_nonneg_left (w802919 v).1 (by linarith : (0 : ℝ) ≤ r)
    have := hrs v
    have := (w998374 v).2
    linarith
  have hw : v943885.v668546 ((j, none) : v943885 r) = ![1, 2, r + 1] := rfl
  have he : v943885.e ((j, none) : v943885 r) = r := rfl
  refine ⟨![Y, E, Δ * Y ^ r * ε], ⟨fun i => ?_, ?_⟩, fun v => ⟨?_, ?_⟩⟩
  · rw [hw]
    fin_cases i
    · exact ⟨w597482, w343434, by simpa using w922070⟩
    · exact ⟨w076856, (show Δ ∣ E from ⟨ε * v532100 j a b, by rw [hE]; ring⟩), by simpa using w070506 w076856 (by linarith) w741805⟩
    · refine ⟨w143865, (show Δ ∣ Δ * Y ^ r * ε from ⟨Y ^ r * ε, by ring⟩), ?_⟩
      have := w070506 w143865 (by nlinarith : 0 ≤ ((r : ℝ) + 1) * θ) fun v =>
        (w998374 v).2.trans (by nlinarith)
      simpa using this
  · show Δ * Y ^ r * ε * v532100 j a b = Y ^ (v943885.e ((j, none) : v943885 r)) * E
    rw [he, hrel]
  · show (r : ℝ) * Real.log (v (Y : F)) ≤ _
    have := mul_le_mul_of_nonneg_left (w802919 v).2 (by linarith : (0 : ℝ) ≤ r)
    linarith [hrs v]
  · show _ ≤ Real.log (v ((Δ * Y ^ r * ε : 𝓞 F) : F))
    have := (w998374 v).1
    nlinarith [mul_le_mul_of_nonneg_left w491648 (by linarith : (0 : ℝ) ≤ r + 1)]

end w439130.Flat.One
