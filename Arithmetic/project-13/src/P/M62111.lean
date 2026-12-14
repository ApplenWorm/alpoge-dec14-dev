import P.M42504
import P.M01568
import P.M79669

noncomputable section
namespace w439130.w906888.w042895.v999155
open NumberField Module w439130.v896959 w439130.w906888
open scoped nonZeroDivisors

namespace w654760
variable {F : Type} [Field F] [NumberField F]

theorem w220405 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

theorem w881864 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ _

theorem w650172 (w : InfinitePlace F) (a b c : F) : w (a - b * c) ≤ w a + w b * w c := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub, map_mul]
  exact (norm_sub_le _ _).trans (by rw [norm_mul])

theorem w357141 (x : 𝓞 F) {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : w168457 x ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB h)

theorem w598950 (x y : 𝓞 F) {B : ℝ} (hB : 1 ≤ B)
    (h : house (x : F) ≤ B * max 1 (house (y : F))) :
    w168457 x ≤ Real.log B + w168457 y := by
  have hy : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  calc w168457 x ≤ Real.log (B * max 1 (house (y : F))) :=
        w357141 x (one_le_mul_of_one_le_of_one_le hB hy) h
    _ = Real.log B + w168457 y := Real.log_mul (by linarith) (by linarith)

theorem w166462 (x y : 𝓞 F) (hx : x ≠ 0) (hμ : 0 < w640820 F)
    (hN : Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * w422681 F) :
    ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 ∧
      ((FractionalIdeal.absNorm ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) :
          ℚ) : ℝ) ≤
        ∏ w : InfinitePlace F, (3 * w640820 F) ^ w.mult := by
  refine ⟨?_, ?_⟩
  · rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
    intro h
    have hmem : x ∈ (Ideal.span {x, y} : Ideal (𝓞 F)) := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hmem
    exact hx hmem
  · rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    push_cast
    rcases (Nat.cast_nonneg (α := ℝ) (Ideal.absNorm (Ideal.span {x, y}))).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · calc ((Ideal.absNorm (Ideal.span {x, y}) : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * w422681 F) :=
            (Real.log_le_iff_le_exp hpos).1 hN
        _ = (3 * w640820 F) ^ finrank ℚ F := by
            rw [w422681, ← Real.log_pow, Real.exp_log (by positivity)]

end w654760

open w654760 in
theorem w799687 (hB : w890842) (hR : w407550) (hC : w495716) :
    w654760 := by
  intro F _ _ x y hx hx1 hN
  have hμ : 2 ≤ w640820 F := (hC F).2.1
  obtain ⟨hI0, hnorm⟩ := w166462 x y hx (by linarith) hN
  obtain ⟨u, w560246, hu⟩ := hB F _ (fun _ => 3 * w640820 F) hI0 (fun _ => by positivity) hnorm
  obtain ⟨M, hMI, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 w560246
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.1 hMI
  obtain ⟨c, hc⟩ := hR F t x hx
  set μ := w640820 F with w795119
  have hM : ∀ w : InfinitePlace F, 3 * μ ^ 2 ≤ w (M : F) ∧ w (M : F) ≤ 9 * μ ^ 2 := fun w => by
    have := hu w
    exact ⟨by nlinarith [this.1], by nlinarith [this.2]⟩
  have hℓ : w422681 F = Real.log (3 * μ) := rfl
  refine ⟨s + c * y, t - c * x, M, by rw [← hst]; ring, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
    rintro rfl
    have := (hM w₀).1
    simp only [map_zero] at this
    nlinarith
  · have w004267 : house (M : F) ≤ (3 * μ) ^ 2 :=
      w220405 _ (by positivity) fun w => (hM w).2.trans (by nlinarith)
    calc w168457 M ≤ Real.log ((3 * μ) ^ 2) := w357141 M (one_le_pow₀ (by linarith)) w004267
      _ = 2 * w422681 F := by rw [Real.log_pow, hℓ]; norm_num
  · have ht : house (((t - c * x : 𝓞 F)) : F) ≤ (3 * μ) * max 1 (house (x : F)) :=
      w220405 _ (by positivity) fun w => (hc w).trans (by
        have h1 : w (x : F) ≤ max 1 (house (x : F)) := (w881864 w _).trans (le_max_right _ _)
        have h2 : (1 : ℝ) ≤ max 1 (house (x : F)) := le_max_left _ _
        nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)])
    have := w598950 (t - c * x) x (by linarith) ht
    rw [hℓ]; linarith
  · have key : ∀ w : InfinitePlace F, w ((s + c * y : 𝓞 F) : F) ≤ 9 * μ ^ 2 + μ * w (y : F) :=
        fun w => by
      have e : ((s + c * y : 𝓞 F) : F) * (x : F) = (M : F) - ((t - c * x : 𝓞 F) : F) * (y : F) := by
        rw [← hst]; push_cast; ring
      have hmul : w (((s + c * y : 𝓞 F) : F) * (x : F)) =
          w ((s + c * y : 𝓞 F) : F) * w (x : F) := by
        simp only [← InfinitePlace.norm_embedding_eq, map_mul]
      have hy0 : 0 ≤ w (y : F) := (norm_nonneg _).trans_eq (InfinitePlace.norm_embedding_eq w _)
      have h1 : w ((s + c * y : 𝓞 F) : F) * w (x : F) ≤ 9 * μ ^ 2 + μ * w (x : F) * w (y : F) := by
        rw [← hmul, e]
        refine (w650172 w _ _ _).trans ?_
        nlinarith [(hM w).2, mul_le_mul_of_nonneg_right (hc w) hy0]
      have w803509 := hx1 w
      rcases le_or_gt (w ((s + c * y : 𝓞 F) : F) - μ * w (y : F)) 0 with h | h
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left w803509 h.le]
    have hs : house (((s + c * y : 𝓞 F)) : F) ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) := by
      refine w220405 _ (by positivity) fun w => (key w).trans ?_
      have h1 : w (y : F) ≤ max 1 (house (y : F)) := (w881864 w _).trans (le_max_right _ _)
      have h2 : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
      calc 9 * μ ^ 2 + μ * w (y : F) ≤ (9 * μ ^ 2 + μ) * max 1 (house (y : F)) := by
            nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)]
        _ ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have := w598950 (s + c * y) y (one_le_pow₀ (by linarith)) hs
    rw [Real.log_pow, ← hℓ] at this
    push_cast at this
    linarith

end w439130.w906888.w042895.v999155

end

noncomputable section
namespace w439130.w906888.w042895.v999155
open NumberField Module MvPolynomial w439130.v896959 w439130.w906888

variable {F : Type} [Field F] [NumberField F]

private theorem w310208 {R : Type} [CommRing R] {q : ℕ}
    {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (c : R) (v : Fin 2 → R) : eval (c • v) G = c ^ q * eval v G := by
  simp only [eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have w795580 : ∑ i, e i = q := by
    rw [← Finsupp.degree_eq_sum]
    by_contra w713276
    exact (mem_support_iff.mp he) (hG.coeff_eq_zero w713276)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, w795580]
  ring

private theorem w061491 {R : Type} [CommRing R] [IsDomain R] {q : ℕ}
    {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {a b a₁ b₁ : R} (hb₁ : b₁ ≠ 0) (hab : a₁ * b = b₁ * a)
    (w573381 : eval ![a, b] G ≠ 0) :
    eval ![a₁, b₁] G ≠ 0 := by
  intro h0
  have w619250 : b • ![a₁, b₁] = b₁ • ![a, b] := by
    simp only [Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    rw [mul_comm b a₁, hab, mul_comm b b₁]
  have h1 : eval (b • ![a₁, b₁]) G = eval (b₁ • ![a, b]) G := by rw [w619250]
  rw [w310208 hG, w310208 hG, h0, mul_zero] at h1
  exact mul_ne_zero (pow_ne_zero _ hb₁) w573381 h1.symm

private theorem w987430 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B)
    (hx : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    w168457 x ≤ Real.log B := by
  unfold w168457
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB ?_)
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
  have := hx (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

private theorem w684593 {x : 𝓞 F} {H : ℝ} (hH : 0 ≤ H) (hx : house (x : F) ≤ Real.exp H) :
    w168457 x ≤ H := by
  unfold w168457
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp H) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (Real.one_le_exp hH) hx)
    _ = H := Real.log_exp H

theorem w505802 (hB : w668278) (hC : w495716) (hSC : w439130.w000119.w834516)
    (hSA : w439130.w000119.w574053) (hSK : w439130.w000119.w907107)
    (hV : w439130.w000119.w096725)
    (hR : w439130.w000119.w107227) (hTS : w439130.w000119.w676265)
    (w569163 : w439130.w000119.w056333) : w613604 := by
  intro F _ _ q G H a b hG hH hcoeff hb w573381 hL
  obtain ⟨-, hμ, -, -, -⟩ := hC F
  obtain ⟨a₁, b₁, hb₁, hab, w225198, hnorm⟩ := hB F a b hb
  set h := w351061.ht ((a : F) / b)
  set μ := w640820 F
  set L := Real.log (2 * (finrank ℚ F + q + 1))
  have w736210 : G ≠ 0 := by rintro rfl; simp at w573381
  have w714569 : 0 < μ := by linarith
  have w203211 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w196687 : Real.log 2 ≤ Real.log μ := Real.log_le_log (by norm_num) hμ
  have w262360 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
  have w767044 : 0 ≤ h := by linarith
  have w837082 : Real.log (3 * μ * Real.exp h) = w422681 F + h := by
    rw [Real.log_mul (by positivity) (Real.exp_pos h).ne', Real.log_exp]; rfl
  have hB1 : 1 ≤ 3 * μ * Real.exp h := by nlinarith [Real.one_le_exp w767044]
  have w959183 : ∀ w : InfinitePlace F, h + Real.log μ ≤ Real.log (max (w (a₁ : F)) (w (b₁ : F))) := by
    intro w
    calc h + Real.log μ = Real.log (μ * Real.exp h) := by
          rw [Real.log_mul w714569.ne' (Real.exp_pos h).ne', Real.log_exp]; ring
      _ ≤ _ := Real.log_le_log (by positivity) (w225198 w).1
  obtain ⟨j, hj, w462811, hwx⟩ := hSC F q G w736210 hG a₁ b₁ _ w959183
  obtain ⟨-, w663438, w510521, -, -⟩ := hSA (𝓞 F) (j : 𝓞 F) G
  have w107972 : eval ![a₁ + j * b₁, b₁] (w051846 j G) = eval ![a₁, b₁] G := w663438 a₁ b₁
  have hv₁ : eval ![a₁, b₁] G ≠ 0 := w061491 hG hb₁ hab w573381
  have hxc : ((a₁ + j * b₁ : 𝓞 F) : F) = (a₁ : F) + j * b₁ := by push_cast; rfl
  have w477261 : Ideal.span {a₁ + (j : 𝓞 F) * b₁, b₁} = Ideal.span {a₁, b₁} :=
    Ideal.span_pair_add_mul_right a₁ b₁ _
  have w627974 : ((j : ℝ) + 1) ≤ finrank ℚ F + q + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have w372449 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w064821 : ∀ i, w168457 (G.coeff i) ≤ H := fun i => w684593 hH (hcoeff i)
  have w740289 : ∀ c : 𝓞 F, (∀ w : InfinitePlace F, w (c : F) ≤ 3 * μ * Real.exp h) → w168457 c ≤
      h + w422681 F :=
    fun c hc => (w987430 hB1 hc).trans w837082.le |>.trans (by linarith)
  have ha₁ : w168457 a₁ ≤ h + w422681 F := w740289 a₁ fun w => (le_max_left _ _).trans (w225198 w).2
  have w673288 : w168457 b₁ ≤ h + w422681 F := w740289 b₁ fun w => (le_max_right _ _).trans (w225198 w).2
  refine ⟨j, a₁ + j * b₁, b₁, hj, by linear_combination hab, hb₁, ?_, ?_, ?_, ?_, w673288, ?_,
      ?_, ?_, ?_⟩
  · show w439130.w000119.w009707 (w439130.w000119.w381272 (j : 𝓞 F) G) 0 1 ≠ 0
    rw [w510521]
    exact w462811
  · rw [w107972]; exact hv₁
  · intro w
    have h1 := hwx w
    rw [← hxc] at h1
    have h2 : h - L ≤ Real.log (w ((a₁ + j * b₁ : 𝓞 F) : F)) := by linarith
    refine ⟨?_, h2⟩
    by_contra hlt
    have := Real.log_nonpos (apply_nonneg w _) (le_of_lt (not_le.mp hlt))
    linarith
  · have hx : ∀ w : InfinitePlace F, w ((a₁ + j * b₁ : 𝓞 F) : F) ≤
        ((j : ℝ) + 1) * (3 * μ * Real.exp h) := by
      intro w
      have hA := (le_max_left _ _).trans (w225198 w).2
      have w287275 := (le_max_right _ _).trans (w225198 w).2
      rw [hxc, ← InfinitePlace.norm_embedding_eq w, map_add, map_mul, map_natCast]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, InfinitePlace.norm_embedding_eq,
          InfinitePlace.norm_embedding_eq]
      nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    refine (w987430 (one_le_mul_of_one_le_of_one_le hj1 hB1) hx).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), w837082]
    linarith [Real.log_le_log (by positivity) w627974]
  · rw [w477261]; exact hnorm
  · rw [w107972]
    refine (hV F q G H a₁ b₁ hG hH w064821).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    nlinarith [max_le ha₁ w673288]
  · have w062432 := hR F q (w439130.w000119.w381272 (j : 𝓞 F) G) _ _ hb₁
      (show w439130.w000119.w009707 _ _ _ ≠ 0 by rw [w663438]; exact hv₁)
    rw [w569163, hTS F q G a b a₁ b₁ hG hb hb₁ hab, w477261] at w062432
    rw [div_le_iff₀ w372449]
    have : w426654 q G a b = w439130.w000119.w708932 q G a b := rfl
    rw [this]
    exact w062432.trans (by linarith)
  · intro i
    refine (hSK F q G H j hG hH w064821 i).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    have := Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left w627974 (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith

end w439130.w906888.w042895.v999155

end

noncomputable section
namespace w439130.w906888.w042895.v999155
open NumberField Module MvPolynomial w439130.v896959 w439130.w906888
open w357961.w560388.w574028 (ex)

private theorem w916644 {R : Type} [CommRing R] {r : ℕ} (z : w966525 r → R)
    (P : MvPolynomial (Fin 2) R) :
    eval z (rename ![(.inl 0 : w966525 r), .inl 1] P) = eval ![z (.inl 0), z (.inl 1)] P := by
  have hz : z ∘ ![(.inl 0 : w966525 r), .inl 1] = ![z (.inl 0), z (.inl 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [eval_rename, hz]

private theorem w881052 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : 𝓞 F)
    (u : Fin n → 𝓞 F)
    (K : ℕ) (e : Fin n → ℕ) (w : InfinitePlace F) (hx : 1 ≤ w (x : F)) (hu : ∀ i, 1 ≤ w (u i : F)) :
    1 ≤ w ((x ^ K * ∏ i, u i ^ e i : 𝓞 F) : F) := by
  push_cast
  rw [map_mul, map_pow, map_prod]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx)
    (Finset.one_le_prod₀ fun i _ => by rw [map_pow]; exact one_le_pow₀ (hu i))

private theorem w395012 (hL : w226634) {F : Type} [Field F] [NumberField F]
    (x : 𝓞 F)
    (hx : x ≠ 0) (c : ℝ) (hc : ∀ w : InfinitePlace F, c ≤ Real.log (w (x : F))) : c ≤
        w370835 x := by
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : ∀ w : InfinitePlace F, 0 < w (x : F) := fun w => w.pos_iff.mpr hxF
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have w463900 : Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∑ w : InfinitePlace F,
      w.mult * Real.log (w (x : F)) := by
    rw [hnorm, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
    simp [Real.log_pow]
  have hsum : finrank ℚ F * c ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hc w) (Nat.cast_nonneg _)
  have key := (hL F x x hx hx).2.2.2.2
  rw [w463900] at key
  nlinarith

theorem w302858 : ∀ (_ : w495716) (_ : w226634) (_ : w613604) (_ : w825341)
    (_ : w334696) (_ : w062039) (_ : w654760), w944542 := by
  intro _ hL hP hN hU hS hB F _ _ q r K G H a b hr hG hH w639332 hb hab hh
  obtain ⟨j, x, y, hj, -, -, hlead, hY, hw, w246520, w331628, hnorm, w108215, w062432, w956423⟩ :=
    hP F q G H a b hG hH w639332 hb hab hh
  set Y := eval ![x, y] (w051846 j G) with w850221
  obtain ⟨β, ζ, s₀, w082500, hs₀, w782281, w245584, w893121⟩ := hN F r (by omega) Y hY
  obtain ⟨u, n₀, y', hn₀, hu0, hfac, w942961, w786353, hlu, w169184, w169087, hwu⟩ := hU F r hr Y hY
  set ψ := ∏ i, u i ^ (ex r i - 1)
  have hx0 : x ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hxF : (x : F) ≠ 0 := w.pos_iff.mp (lt_of_lt_of_le one_pos (hw w).1)
    exact fun h => hxF (by rw [h]; exact_mod_cast rfl)
  have w774950 : ψ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu0 i)
  have w018247 : x ^ K * ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) w774950
  have w667744 : ∀ w : InfinitePlace F, 1 ≤ w ((x ^ K * ψ : 𝓞 F) : F) := fun w =>
    w881052 x u K _ w (hw w).1 fun i => hwu w i
  obtain ⟨ζ', ρ', hsplit, w426058, w536259⟩ := hS F β ζ s₀ (x ^ K * ψ) w082500 w018247 w667744
  obtain ⟨s', t', M, w358853, w646646, w104236, hlt', w091296⟩ := hB F x y hx0 (fun w => (hw w).1) hnorm
  have w922451 : w351061.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ w370835 x :=
    w395012 hL x hx0 _ fun w => (hw w).2
  have hlφ : w370835 (x ^ K * ψ) = K * w370835 x + w370835 ψ := by
    rw [(hL F (x ^ K) ψ (pow_ne_zero _ hx0) w774950).2.2.1, (hL F x x hx0 hx0).2.2.2.1 K]
  have w275597 : w168457 (x ^ K * ψ) ≤ K * w168457 x + w168457 ψ := by
    linarith [(w439130.F.w220073 F (x ^ K) ψ).1, w439130.F.w788719 w439130.F.w220073 x K]
  refine ⟨j, Sum.elim ![x, y, β, Y * ζ ^ r, ζ', ρ', y', x ^ K * ψ, s', t'] u, s₀, n₀, M, ?_⟩
  refine
    { rel := ?_
      shift := hj
      lead := hlead
      w582849 := hY
      ne := ⟨hs₀, hn₀, w646646, hx0, w018247⟩
      coeff := w956423
      const := ⟨w782281, w942961, w104236⟩
      value := w108215
      point := ⟨w246520, w331628, w922451⟩
      unit := ⟨w245584, w893121⟩
      w464261 := ?_
      w898368 := ?_
      sizes := ⟨w426058, (by linarith : w168457 ρ' ≤ w168457 β + 3 * w422681 F), w786353, w091296, hlt', hlu⟩ }
  · intro i
    fin_cases i <;>
      simp only [w597723, w916644, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul,
          map_add,
        map_pow, map_prod, eval_C, eval_X, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue] <;>
      try simp only [← w850221]
    · rw [← w082500]; ring
    · exact sub_eq_zero.mpr hfac
    · exact sub_eq_zero.mpr hsplit
    · exact sub_self _
    · exact sub_eq_zero.mpr w358853
  · show K * w370835 x + ((1 - 2 / (r : ℝ)) * w370835 Y - w426654 q G a b - w422681 F) ≤
      w370835 (x ^ K * ψ)
    rw [hlφ]
    linarith
  · show w168457 (x ^ K * ψ) ≤ K * w168457 x + w370835 Y + r ^ 4 * w422681 F
    linarith

end w439130.w906888.w042895.v999155

end
