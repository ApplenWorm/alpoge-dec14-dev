import P.M34108

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace w439130.Flat.v033979
open MvPolynomial NumberField v896959 w439130.w906888 Module IsDedekindDomain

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

private theorem w188760 {x : 𝓞 F} {c : ℝ} (h : w168457 x ≤ c) (v : InfinitePlace F) :
    v (x : F) ≤ Real.exp c := by
  unfold w168457 at h
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)] at h
  exact (w881864 v _).trans ((le_max_right _ _).trans h)

private theorem w320244 (hT : w699321) (hL : w332718) {x : 𝓞 F} (hx : x ∈ w569765 F) :
    w780992 2 x := by
  refine hT _ x (hL F x fun v e hd _ => ?_)
  have w573381 : v.asIdeal ^ (e - 1) ≠ ⊥ := pow_ne_zero _ v.ne_bot
  have hN : 0 < Ideal.absNorm (v.asIdeal ^ (e - 1)) := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 w573381)
  refine ⟨0, Ideal.absNorm (v.asIdeal ^ (e - 1)), Ideal.absNorm_mem _, hN, ?_⟩
  rw [zero_pow hN.ne', sub_zero]
  exact Ideal.le_of_dvd hd hx

private theorem w678574 : 1 ≤ |(discr F : ℝ)| := by
  have := Int.one_le_abs (discr_ne_zero F); exact_mod_cast this

private theorem w348954 : (Ideal.absNorm (w569765 F) : ℝ) ≤ |(discr F : ℝ)| ^ 2 := by
  have hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (discr F).natAbs := absNorm_differentIdeal F (𝓞 F)
  have w713276 : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) ≠ 0 := by
    rw [hD]; exact Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have w062432 : Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical ≤ Ideal.absNorm (differentIdeal ℤ (𝓞 F)) :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero w713276) (Ideal.absNorm_dvd_absNorm_of_le Ideal.le_radical)
  have h : Ideal.absNorm (w569765 F) ≤ (discr F).natAbs ^ 2 := by
    rw [w569765, map_mul, ← hD, sq]; exact Nat.mul_le_mul_left _ w062432
  calc (Ideal.absNorm (w569765 F) : ℝ) ≤ (((discr F).natAbs ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    _ = |(discr F : ℝ)| ^ 2 := by push_cast [Nat.cast_natAbs, Int.cast_abs]; rfl

private theorem w430915 : w569765 F ≠ ⊥ := by
  intro h
  have := w348954 (F := F)
  have h0 : Ideal.absNorm (w569765 F) = 0 := Ideal.absNorm_eq_zero_iff.2 h
  have hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) ≠ 0 := by
    rw [absNorm_differentIdeal F (𝓞 F)]; exact Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have hR : (differentIdeal ℤ (𝓞 F)).radical ≠ ⊥ := fun h' =>
    hD (Ideal.absNorm_eq_zero_iff.2 (le_bot_iff.1 (h' ▸ Ideal.le_radical)))
  have hD' : differentIdeal ℤ (𝓞 F) ≠ ⊥ := fun h' => hD (Ideal.absNorm_eq_zero_iff.2 h')
  exact mul_ne_zero hD' hR h

private theorem w654594 {θ : ℝ} (hθ : w399445 2 F ≤ θ) :
    2 * Real.log |(discr F : ℝ)| + finrank ℚ F * Real.log (3 * w640820 F) ≤ finrank ℚ F * (θ / 2) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w110546 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w714531 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg w110546
  have hR : 0 ≤ w836812 F := div_nonneg (Real.log_nonneg w678574) hd.le
  have hc : Real.log (3 * w640820 F) = Real.log 6 + 2 * Real.log (finrank ℚ F) + w836812 F := by
    unfold w640820
    rw [show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F)) =
        6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_exp]
    push_cast; ring
  have w911673 : Real.log 6 ≤ 5 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)]
  have w463900 : Real.log |(discr F : ℝ)| = finrank ℚ F * w836812 F := by
    unfold w836812; field_simp
  unfold w399445 at hθ
  push_cast at hθ
  have key : 3 * w836812 F + Real.log 6 + 2 * Real.log (finrank ℚ F) ≤ θ / 2 := by nlinarith
  rw [hc, w463900]
  nlinarith [mul_le_mul_of_nonneg_left key hd.le]

private theorem w331937 (hB : w890842) (T : InfinitePlace F → ℝ) (hT : ∀ v, 0 < T v)
    (hsum : 2 * Real.log |(discr F : ℝ)| + finrank ℚ F * Real.log (3 * w640820 F) ≤
      ∑ v, (v.mult : ℝ) * Real.log (T v)) :
    ∃ u : 𝓞 F, u ∈ w569765 F ∧ u ≠ 0 ∧ ∀ v : InfinitePlace F, T v / 3 ≤ v (u : F) ∧ v (u : F) ≤ T v := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < w640820 F := by unfold w640820; positivity
  have h3μ : (0 : ℝ) < 3 * w640820 F := by positivity
  set N : InfinitePlace F → ℝ := fun v => T v / (3 * w640820 F) with w902749
  have hN : ∀ v, 0 < N v := fun v => div_pos (hT v) h3μ
  have w098827 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have w728137 : ((Ideal.absNorm (w569765 F) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    have h1 : ∏ w, N w ^ w.mult = Real.exp (∑ w, (w.mult : ℝ) * Real.log (N w)) := by
      rw [Real.exp_sum]; refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul, Real.exp_log (hN w)]
    have h2 : ∑ w, (w.mult : ℝ) * Real.log (N w) =
        ∑ w, (w.mult : ℝ) * Real.log (T w) - finrank ℚ F * Real.log (3 * w640820 F) := by
      simp only [w902749, Real.log_div (hT _).ne' h3μ.ne', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w098827]
    push_cast
    calc (Ideal.absNorm (w569765 F) : ℝ) ≤ |(discr F : ℝ)| ^ 2 := w348954
      _ ≤ _ := by
        rw [h1, h2, ← Real.exp_log (pow_pos (one_pos.trans_le w678574) 2), Real.log_pow]
        exact Real.exp_le_exp.2 (by push_cast; linarith)
  obtain ⟨u, hu, hw⟩ := hB F ((w569765 F : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) N
    (FractionalIdeal.coeIdeal_ne_zero.2 w430915) hN (by rw [FractionalIdeal.coeIdeal_absNorm]; exact w728137)
  obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hb : ∀ v : InfinitePlace F, T v / 3 ≤ v (y : F) ∧ v (y : F) ≤ T v := by
    intro v
    have w573381 := hw v
    have e1 : w640820 F * N v = T v / 3 := by simp only [w902749]; field_simp
    have e2 : 3 * w640820 F * N v = T v := by simp only [w902749]; field_simp
    exact ⟨e1 ▸ w573381.1, e2 ▸ w573381.2⟩
  refine ⟨y, hy, ?_, hb⟩
  rintro rfl
  have v0 := (hb (Classical.arbitrary (InfinitePlace F))).1
  simp at v0
  linarith [hT (Classical.arbitrary (InfinitePlace F))]

private theorem w122703 {x : 𝓞 F} (hx : x ≠ 0) : (x : F) ≠ 0 := by exact_mod_cast hx

private theorem w315742 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (w122703 hx)

private theorem w070506 {x : 𝓞 F} (hx : x ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, Real.log (v (x : F)) ≤ c) : w168457 x ≤ c :=
  w987430 hc fun v => (Real.log_le_iff_le_exp (w315742 hx v)).1 (h v)

private theorem w670286 (v : InfinitePlace F) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (v ((x * y : 𝓞 F) : F)) = Real.log (v (x : F)) + Real.log (v (y : F)) := by
  have e : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := by norm_cast
  rw [e, map_mul, Real.log_mul (w315742 hx v).ne' (w315742 hy v).ne']

private theorem w670916 (v : InfinitePlace F) (x : 𝓞 F) (n : ℕ) :
    Real.log (v ((x ^ n : 𝓞 F) : F)) = n * Real.log (v (x : F)) := by
  have e : ((x ^ n : 𝓞 F) : F) = (x : F) ^ n := by norm_cast
  rw [e, map_pow, Real.log_pow]

private theorem w719416 {z s : ℝ} (hz : 0 < z) (h : Real.exp s / 3 ≤ z ∧ z ≤ Real.exp s) :
    s - Real.log 3 ≤ Real.log z ∧ Real.log z ≤ s := by
  constructor
  · rw [Real.le_log_iff_exp_le hz, Real.exp_sub, Real.exp_log (by norm_num)]; exact h.1
  · rw [Real.log_le_iff_le_exp hz]; exact h.2

private theorem w079349 (r : ℕ) (j : Fin 3) : v943885.v668546 (.inr j : v943885 r) = ![1, 2, r + 2, 7, 7] := rfl

private theorem w810408 (r : ℕ) (j : Fin 3) :
    v943885.w393435 (.inr j : v943885 r) = ![1, 1, 1, 1, 2, r + 2] := by
  ext s; fin_cases s <;> rfl

private theorem w077712 (a b : 𝓞 F) (r : ℕ) (j : Fin 3) (t : Fin 5 → 𝓞 F) :
    (∀ s, aeval (w420708 a b t) (v943885.v489398 (.inr j : v943885 r) s) =
      ![![a, b, a + b] j, ![b, a, a] j, ![a, b, a + b] j, t 0, t 1, t 2] s) ∧
    aeval (w420708 a b t) (v943885.v748800 (.inr j : v943885 r)) = t 2 * ![a, b, a + b] j - t 0 ^ r * (t 1 * ![b, a, a] j) := by
  constructor
  · intro s
    fin_cases s <;> fin_cases j <;>
      simp [v943885.v489398, v943885.v206528, v943885.snd, v943885.top, v943885.shift, v943885.v761929, v943885.w185648, w420708]
  · fin_cases j <;> simp [v943885.v748800, v943885.v206528, v943885.snd, v943885.top, v943885.v791575, v943885.shift, v943885.v761929,
      v943885.w185648, v943885.e, v943885.k, w420708]

private theorem w634556 {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : v696127 x θ a b) (j : Fin 3) :
    ![a, b, a + b] j ≠ 0 ∧ ![b, a, a] j ≠ 0 ∧ w168457 (![a, b, a + b] j) ≤ θ ∧ w168457 (![b, a, a] j) ≤ θ ∧
    ![a, b, a + b] j ∈ w569765 F ∧ ![b, a, a] j ∈ w569765 F ∧
    ∀ v : InfinitePlace F, (∀ i, v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
      v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![b, a, a] j : 𝓞 F) : F) ∧
      Real.exp (θ - 4) ≤ v ((![b, a, a] j : 𝓞 F) : F) := by
  obtain ⟨⟨_, w713276⟩, ⟨ha, hb'⟩, ⟨hla, hlb, w833458, _⟩, w112245⟩ := hb
  have ha0 : a ≠ 0 := fun h => w713276 (by rw [h]; ring)
  have w055743 : b ≠ 0 := fun h => w713276 (by rw [h]; ring)
  have w110892 : a + b ≠ 0 := fun h => w713276 (by rw [h]; ring)
  have w761756 : a + b ∈ w569765 F := Ideal.add_mem _ ha hb'
  have w694113 : Real.exp (θ - 4) ≤ Real.exp (θ - 3) := Real.exp_le_exp.2 (by linarith)
  fin_cases j
  · refine ⟨ha0, w055743, hla, hlb, ha, hb', fun v w573381 => ?_⟩
    have h1 : v (a : F) ≤ v (b : F) := w573381 1
    exact ⟨h1, w694113.trans ((w112245 v).trans (max_eq_right h1).le)⟩
  · refine ⟨w055743, ha0, hlb, hla, hb', ha, fun v w573381 => ?_⟩
    have h1 : v (b : F) ≤ v (a : F) := w573381 0
    exact ⟨h1, w694113.trans ((w112245 v).trans (max_eq_left h1).le)⟩
  · refine ⟨w110892, ha0, w833458, hla, w761756, ha, fun v w573381 => ?_⟩
    have h0 : v ((a + b : 𝓞 F) : F) ≤ v (a : F) := w573381 0
    have w631905 : v (b : F) ≤ v ((a + b : 𝓞 F) : F) + v (a : F) := by
      have h := v.1.add_le ((a + b : 𝓞 F) : F) (-(a : F))
      have e : ((a + b : 𝓞 F) : F) + -(a : F) = (b : F) := by push_cast; ring
      rw [e, AbsoluteValue.map_neg] at h
      exact h
    have he : 2 * Real.exp (θ - 4) ≤ Real.exp (θ - 3) := by
      rw [show θ - 3 = (θ - 4) + 1 by ring, Real.exp_add]
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith [Real.exp_pos (θ - 4)]
    have hmax : max (v (a : F)) (v (b : F)) ≤ 2 * v (a : F) := max_le (by linarith [apply_nonneg v (a : F)])
      (by linarith)
    refine ⟨h0, ?_⟩
    have := (w112245 v).trans hmax
    show Real.exp (θ - 4) ≤ v (a : F)
    linarith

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

theorem w833554 : w686136 := by
  intro hR hT hL hB F _ _ x θ a b r j hr w262054 hb
  obtain ⟨w308160, w341381, hll, hll', hlm, w083024, w159613⟩ := w634556 hb j
  have w826614 : w399445 2 F ≤ θ := hb.le.2.2.2
  have w365541 := fun t => (w077712 (F := F) a b r j t).1
  have hrel := fun t => (w077712 (F := F) a b r j t).2
  set l : 𝓞 F := ![a, b, a + b] j
  set l' : 𝓞 F := ![b, a, a] j
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have w367731 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have w965683 : 0 ≤ θ := by linarith
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w098827 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hA : ∀ v : InfinitePlace F, Real.log (v (l : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (w315742 w308160 v)).2 (w188760 hll v)
  have hA' : ∀ v : InfinitePlace F, Real.log (v (l' : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (w315742 w341381 v)).2 (w188760 hll' v)
  have w376696 : θ / r ≤ θ / 2 := div_le_div_of_nonneg_left w965683 (by norm_num) w367731
  have w600187 : finrank ℚ F * (θ / 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Real.exp (θ - (θ - Real.log (v (l : F))) / r)) := by
    simp only [Real.log_exp]
    have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - (θ - Real.log (v (l : F))) / r) =
        finrank ℚ F * (θ - θ / r) + (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F))) / r := by
      rw [Finset.sum_div, ← w098827, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      field_simp
      ring
    rw [e]
    have h2 : 0 ≤ (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F))) / r :=
      div_nonneg (w130868 w308160) hr0.le
    have h3 := mul_le_mul_of_nonneg_left (show θ / 2 ≤ θ - θ / r by linarith) hd.le
    linarith
  have w358689 : finrank ℚ F * (θ / 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Real.exp (2 * θ - Real.log (v (l : F)))) := by
    simp only [Real.log_exp]
    calc finrank ℚ F * (θ / 2) ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * θ := by
          rw [← Finset.sum_mul, w098827]; nlinarith
      _ ≤ _ := Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (by linarith [hA v]) (Nat.cast_nonneg _)
  obtain ⟨t0, w212866, w039585, w846707⟩ := w331937 hB (fun v => Real.exp (θ - (θ - Real.log (v (l : F))) / r))
    (fun v => Real.exp_pos _) ((w654594 w826614).trans w600187)
  obtain ⟨μ, hμm, w374607, hμ⟩ := w331937 hB (fun v => Real.exp (2 * θ - Real.log (v (l : F))))
    (fun v => Real.exp_pos _) ((w654594 w826614).trans w358689)
  have hτ : ∀ v : InfinitePlace F, θ - (θ - Real.log (v (l : F))) / r - Real.log 3 ≤ Real.log (v (t0 : F)) ∧
      Real.log (v (t0 : F)) ≤ θ - (θ - Real.log (v (l : F))) / r := fun v =>
    w719416 (w315742 w039585 v) (w846707 v)
  have hm : ∀ v : InfinitePlace F, 2 * θ - Real.log (v (l : F)) - Real.log 3 ≤ Real.log (v (μ : F)) ∧
      Real.log (v (μ : F)) ≤ 2 * θ - Real.log (v (l : F)) := fun v => w719416 (w315742 w374607 v) (hμ v)
  have hq : ∀ v : InfinitePlace F, 0 ≤ (θ - Real.log (v (l : F))) / r := fun v =>
    div_nonneg (by linarith [hA v]) hr0.le
  have hqr : ∀ v : InfinitePlace F, (r : ℝ) * ((θ - Real.log (v (l : F))) / r) = θ - Real.log (v (l : F)) :=
    fun v => mul_div_cancel₀ _ hr0.ne'
  have w076856 : μ * l ≠ 0 := mul_ne_zero w374607 w308160
  have w143865 : μ * t0 ^ r * l' ≠ 0 := mul_ne_zero (mul_ne_zero w374607 (pow_ne_zero _ w039585)) w341381
  have w138262 : ∀ v : InfinitePlace F,
      Real.log (v ((μ * l : 𝓞 F) : F)) = Real.log (v (μ : F)) + Real.log (v (l : F)) := fun v =>
    w670286 v w374607 w308160
  have w555781 : ∀ v : InfinitePlace F, Real.log (v ((μ * t0 ^ r * l' : 𝓞 F) : F)) =
      Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)) := fun v => by
    rw [w670286 v (mul_ne_zero w374607 (pow_ne_zero _ w039585)) w341381, w670286 v w374607 (pow_ne_zero _ w039585),
      w670916]
  have w065057 : ∀ v : InfinitePlace F, (r : ℝ) * Real.log (v (t0 : F)) ≤ r * θ - (θ - Real.log (v (l : F))) ∧
      r * θ - (θ - Real.log (v (l : F))) - r * Real.log 3 ≤ r * Real.log (v (t0 : F)) := by
    intro v
    have h1 := mul_le_mul_of_nonneg_left (hτ v).2 hr0.le
    have h2 := mul_le_mul_of_nonneg_left (hτ v).1 hr0.le
    rw [mul_sub, hqr v] at h1
    rw [mul_sub, mul_sub, hqr v] at h2
    exact ⟨h1, h2⟩
  have w262220 : w168457 t0 ≤ θ := w070506 w039585 w965683 fun v => by linarith [(hτ v).2, hq v]
  have w065503 : w168457 (μ * l) ≤ 2 * θ := w070506 w076856 (by linarith) fun v => by
    rw [w138262]; linarith [(hm v).2]
  have hln : w168457 (μ * t0 ^ r * l') ≤ (r + 2) * θ := w070506 w143865 (mul_nonneg (by positivity) w965683) fun v => by
    rw [w555781]; nlinarith [(hm v).2, (w065057 v).1, hA' v]
  have w313712 : ∀ v : InfinitePlace F, v ((1 : 𝓞 F) : F) ≤ Real.exp (((7 : ℕ) : ℝ) * θ) := fun v => by
    have e : ((1 : 𝓞 F) : F) = 1 := by norm_cast
    rw [e, map_one]; exact Real.one_le_exp (by positivity)
  have w579418 : ∀ v : InfinitePlace F, v ((0 : 𝓞 F) : F) ≤ Real.exp (((7 : ℕ) : ℝ) * θ) := fun v => by
    have e : ((0 : 𝓞 F) : F) = 0 := by norm_cast
    rw [e, map_zero]; exact (Real.exp_pos _).le
  refine ⟨![t0, μ * l, μ * t0 ^ r * l', 1, 0], ⟨⟨rfl, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i
    rw [w079349]
    fin_cases i
    · show w780992 2 t0 ∧ w168457 t0 ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨w320244 hT hL w212866, by rw [Nat.cast_one, one_mul]; exact w262220⟩
    · show w780992 2 (μ * l) ∧ w168457 (μ * l) ≤ ((2 : ℕ) : ℝ) * θ
      exact ⟨w320244 hT hL (Ideal.mul_mem_left _ _ hlm), by push_cast; exact w065503⟩
    · show w780992 2 (μ * t0 ^ r * l') ∧ w168457 (μ * t0 ^ r * l') ≤ ((r + 2 : ℕ) : ℝ) * θ
      exact ⟨w320244 hT hL (Ideal.mul_mem_left _ _ w083024), by push_cast; exact hln⟩
    · show w780992 2 (1 : 𝓞 F) ∧ w168457 (1 : 𝓞 F) ≤ ((7 : ℕ) : ℝ) * θ
      exact ⟨by simpa using (hR (𝓞 F) 2).1 1, w987430 (by positivity) w313712⟩
    · show w780992 2 (0 : 𝓞 F) ∧ w168457 (0 : 𝓞 F) ≤ ((7 : ℕ) : ℝ) * θ
      exact ⟨w320244 hT hL (Ideal.zero_mem _), w987430 (by positivity) w579418⟩
  · rw [hrel]
    show μ * t0 ^ r * l' * l - t0 ^ r * (μ * l * l') = 0
    ring
  · intro s
    rw [w365541, w810408]
    fin_cases s
    · show l ≠ 0 ∧ w168457 l ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨w308160, by rw [Nat.cast_one, one_mul]; exact hll⟩
    · show l' ≠ 0 ∧ w168457 l' ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨w341381, by rw [Nat.cast_one, one_mul]; exact hll'⟩
    · show l ≠ 0 ∧ w168457 l ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨w308160, by rw [Nat.cast_one, one_mul]; exact hll⟩
    · show t0 ≠ 0 ∧ w168457 t0 ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨w039585, by rw [Nat.cast_one, one_mul]; exact w262220⟩
    · show μ * l ≠ 0 ∧ w168457 (μ * l) ≤ ((2 : ℕ) : ℝ) * θ
      exact ⟨w076856, by push_cast; exact w065503⟩
    · show μ * t0 ^ r * l' ≠ 0 ∧ w168457 (μ * t0 ^ r * l') ≤ ((r + 2 : ℕ) : ℝ) * θ
      exact ⟨w143865, by push_cast; exact hln⟩
  · intro v w573381 o
    obtain ⟨w202192, w085552⟩ := w159613 v w573381
    have hAB : Real.log (v (l : F)) ≤ Real.log (v (l' : F)) := Real.log_le_log (w315742 w308160 v) w202192
    have w503436 : θ - 4 ≤ Real.log (v (l' : F)) := (Real.le_log_iff_exp_le (w315742 w341381 v)).2 w085552
    have w317100 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    have w512250 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have w573582 : (r : ℝ) * Real.log 3 ≤ 2 * r := by nlinarith
    have w890949 : (θ - Real.log (v (l : F))) / r ≤ θ - Real.log (v (l : F)) := by
      nlinarith [hqr v, hq v, mul_nonneg (show (0 : ℝ) ≤ r - 1 by linarith) (hq v)]
    have ho : ∀ s, o s = ![θ - Real.log (v (l : F)), θ - Real.log (v (l' : F)), θ - Real.log (v (l : F)),
        θ - Real.log (v (t0 : F)), 2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F))),
        (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)))] s := by
      intro s
      show w570704 (.inr j : v943885 r) θ a b ![t0, μ * l, μ * t0 ^ r * l', 1, 0] v s = _
      unfold w570704
      rw [w365541, w810408]
      fin_cases s
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l : F)) = θ - Real.log (v (l : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l' : F)) = θ - Real.log (v (l' : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l : F)) = θ - Real.log (v (l : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (t0 : F)) = θ - Real.log (v (t0 : F)); push_cast; ring
      · show ((2 : ℕ) : ℝ) * θ - Real.log (v ((μ * l : 𝓞 F) : F)) =
          2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F)))
        rw [w138262]; push_cast; ring
      · show ((r + 2 : ℕ) : ℝ) * θ - Real.log (v ((μ * t0 ^ r * l' : 𝓞 F) : F)) =
          (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)))
        rw [w555781]; push_cast; ring
    have h0 : o 0 = θ - Real.log (v (l : F)) := ho 0
    have h1 : o 1 = θ - Real.log (v (l' : F)) := ho 1
    have h2 : o 2 = θ - Real.log (v (l : F)) := ho 2
    have h3 : o 3 = θ - Real.log (v (t0 : F)) := ho 3
    have h4 : o 4 = 2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F))) := ho 4
    have h5 : o 5 = (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F))) := ho 5
    have w509497 := hτ v
    have w495259 := hm v
    have w216096 := w065057 v
    have hqv := hq v
    have hAv := hA v
    have w946818 := hA' v
    refine ⟨⟨fun s => ?_, ⟨?_, ?_, fun _ => ?_⟩, ?_, ⟨?_, ?_, ?_, fun h => (Bool.false_ne_true h).elim⟩⟩, ?_, ?_⟩
    · fin_cases s
      · show 0 ≤ o 0; rw [h0]; linarith
      · show 0 ≤ o 1; rw [h1]; linarith
      · show 0 ≤ o 2; rw [h2]; linarith
      · show 0 ≤ o 3; rw [h3]; linarith
      · show 0 ≤ o 4; rw [h4]; linarith
      · show 0 ≤ o 5; rw [h5]; linarith
    · rw [h0, h1]; linarith
    · rw [h1, h2]; linarith
    · rw [h0, h2]
    · show ((1 : ℕ) : ℝ) * (o 5 + o 2) = ((r : ℕ) : ℝ) * o 3 + ((1 : ℕ) : ℝ) * (o 4 + o 1)
      rw [h5, h2, h3, h4, h1]; push_cast; ring
    · rw [h0, h1, h2, h3]; linarith
    · rw [h0, h1, h2, h4]; linarith
    · rw [h0, h1, h2, h5]; linarith
    · rw [h1]; linarith
    · rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]; linarith

end w439130.Flat.v033979
