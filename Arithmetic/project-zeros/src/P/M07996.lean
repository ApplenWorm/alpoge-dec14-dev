module

public import P.M69444
public import P.M48366
public import P.M68843
public import P.M13231
public import P.M00099
public import P.M29024
public import P.M26364
public import P.M59847
public import P.M22129
public import P.M51185
public import P.M67268
public import P.M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w114285

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

namespace w340950

theorem w188270 {X σ : Type} [MetricSpace X] [w903466 X] [v767560 X] (u v : σ → X) (l : List σ) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun k => dist (u k) (v k)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

theorem w377017 {X σ : Type} [MetricSpace X] [w903466 X] [v767560 X] (s : Finset σ) (u v : σ → X) :
    dist (w381257 s u) (w381257 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  exact w188270 u v s.toList

theorem w775159 {A B : w131897 → Prop} (h : ∀ o, A o → B o) : w357961.w080701.v780494 A ≤ w357961.w080701.v780494 B := by
  unfold w357961.w080701.v780494
  exact measureReal_mono (fun o ho => h o ho)

theorem w891172 (A B : w131897 → Prop) :
    w357961.w080701.v780494 (fun o => A o ∨ B o) ≤ w357961.w080701.v780494 A + w357961.w080701.v780494 B := by
  unfold w357961.w080701.v780494
  rw [Set.ofPred_or]
  exact measureReal_union_le _ _

theorem w587658 {r n : ℕ} {𝒥 : Set ℝ} (w117811 : MeasurableSet 𝒥) (hrn : r ≤ n) (t : ℝ≥0) :
    w192414 n (t • v993865 r r (𝒥.indicator fun _ => (1 : ℝ≥0))) := fun i => by
  rw [w920300.w685658.w908951]
  refine w883580.w747117.w491507 (w883580.Cone.w447364 (measurable_const.indicator w117811) ⟨1, fun μ => ?_⟩ hrn) _
  by_cases h : μ ∈ 𝒥
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem w860223 {l N : ℕ} [NeZero N] {Z₁ Z₂ : w131897 → Fin l → ZMod N} (h₁ : Loc Z₁) (h₂ : Loc Z₂) {q : ℝ}
    (hq : w357961.w080701.v780494 (fun o => Z₁ o ≠ Z₂ o) ≤ q) (w423175 : q ≤ 1 / 2) :
    w357961.w080701.H (fun o => Z₁ o - Z₂ o) ≤ 3 * √q + q * ((l : ℝ) * Real.log N) := by
  have hL : Loc (fun o => Z₁ o - Z₂ o) :=
    (h₁.v908891 h₂).comp (fun x : (Fin l → ZMod N) × (Fin l → ZMod N) => x.1 - x.2)
  have hF := w357961.w080701.w304879 hL 0
  have hp : w357961.w080701.v780494 (fun o => Z₁ o - Z₂ o ≠ 0) = w357961.w080701.v780494 (fun o => Z₁ o ≠ Z₂ o) :=
    w357961.w080701.w063112.w262259 fun o => by rw [Ne, sub_eq_zero]
  have hp0 : 0 ≤ w357961.w080701.v780494 (fun o => Z₁ o ≠ Z₂ o) := w357961.w080701.w063112.w814336 _
  have hcard : Real.log (Fintype.card (Fin l → ZMod N)) = (l : ℝ) * Real.log N := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have w463900 : 0 ≤ (l : ℝ) * Real.log N := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg N)
  have w427748 : Real.binEntropy (w357961.w080701.v780494 (fun o => Z₁ o ≠ Z₂ o)) ≤ 3 * √q :=
    (w883580.w116633 hp0 (hq.trans w423175)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) (by norm_num))
  rw [hp, hcard] at hF
  exact hF.trans (add_le_add w427748 (mul_le_mul_of_nonneg_right hq w463900))

theorem w801517 {κ m N : ℕ} {τ₁ τ₂ : ℝ} {R E₁ E₂ : w536022 κ m → w131897 → ZMod N}
    (h₁ : ∀ α, w357961.w080701.v780494 (fun o => E₁ α o ≠ R α o) ≤ τ₁)
    (h₂ : ∀ α, w357961.w080701.v780494 (fun o => E₂ α o ≠ R α o) ≤ τ₂) (k : Fin κ) :
    w357961.w080701.v780494 (fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) ≠ fun l => E₂ (k, l) o) ≤
      ((m : ℝ) + 1) * (τ₁ + τ₂) := by
  have himp : ∀ o, ((fun l : Fin (m + 1) => E₁ (k, l) o) ≠ fun l => E₂ (k, l) o) →
      ∃ l ∈ (Finset.univ : Finset (Fin (m + 1))), (E₁ (k, l) o ≠ R (k, l) o ∨ E₂ (k, l) o ≠ R (k, l) o) := by
    intro o h
    by_contra hc
    push Not at hc
    exact h (funext fun l => (hc l (Finset.mem_univ l)).1.trans (hc l (Finset.mem_univ l)).2.symm)
  calc _ ≤ _ := w775159 himp
    _ ≤ ∑ l ∈ (Finset.univ : Finset (Fin (m + 1))),
          w357961.w080701.v780494 (fun o => E₁ (k, l) o ≠ R (k, l) o ∨ E₂ (k, l) o ≠ R (k, l) o) :=
      w883580.w370327 _ _
    _ ≤ ∑ _l ∈ (Finset.univ : Finset (Fin (m + 1))), (τ₁ + τ₂) :=
      Finset.sum_le_sum fun l _ => (w891172 _ _).trans (add_le_add (h₁ (k, l)) (h₂ (k, l)))
    _ = ((m : ℝ) + 1) * (τ₁ + τ₂) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

end w340950

theorem w703473 : ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T → w648824.w841544 sc →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)), (m : ℝ) * Real.log (P : ℕ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ϖ : ℝ≥0), 0 < ϖ → ∀ 𝒥 : Set ℝ, MeasurableSet 𝒥 →
    ∀ (τ₁ τ₂ : ℝ), τ₁ ≤ sc.T⁻¹ ^ 80 → τ₂ ≤ sc.T⁻¹ ^ 80 →
    ∀ (V : w536022 κ m → w131897 → ℤ) (E₁ E₂ : w536022 κ m → w131897 → ZMod ((P : ℕ) ^ m)), w098394 τ₁ E₁ V → w098394 τ₂ E₂ V →
      dist (ϖ⁻¹ • w211686 (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₁ (k, i) o))
        (ϖ⁻¹ • w211686 (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₂ (k, i) o)) ≤
          w648824.v670591 sc 4 / 2 := by
  refine ⟨1, ?_⟩
  intro w sc Θ w744425 w671688 w890153 κ m _hm w394628 w263410 P h7 w780938 ϖ hϖ 𝒥 w117811 τ₁ τ₂ hτ₁ hτ₂ V E₁ E₂ w371426 w463963
  obtain ⟨w017283, -, -⟩ := w890153
  have w879478 : (100 : ℝ) ≤ sc.T :=
    le_trans ((show (100 : ℝ) ≤ 10 ^ 2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) w017283
  clear w017283
  have w404670 : 0 < sc.T := by linarith
  have w517208 : Θ ≤ sc.T := by simpa using w671688
  have w459353 : (m : ℝ) ≤ sc.T := w394628.trans w517208
  have w544534 : (κ : ℝ) ≤ sc.T := w263410.trans w517208
  have hrp : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w011886 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have w418460 : (m : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := w780938.trans hrp
  have w032394 : sc.T⁻¹ ≤ w920300.w648824.v670591 sc 4 := by
    unfold w920300.w648824.v670591
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  set u : ℝ := sc.T⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr w404670
  have w000959 : sc.T * u = 1 := mul_inv_cancel₀ w404670.ne'
  have hu1 : u ≤ 1 / 100 := by nlinarith
  have hq : ∀ k : Fin κ, w357961.w080701.v780494 (fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) ≠ fun l => E₂ (k, l) o) ≤
      4 * u ^ 79 := by
    intro k
    refine (w340950.w801517 w371426.2 w463963.2 k).trans ?_
    calc ((m : ℝ) + 1) * (τ₁ + τ₂) ≤ ((m : ℝ) + 1) * (2 * u ^ 80) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (2 * sc.T) * (2 * u ^ 80) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 4 * u ^ 79 := by linear_combination (4 * u ^ 79) * w000959
  have hH : ∀ k : Fin κ,
      √(w357961.w080701.H fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) - fun l => E₂ (k, l) o) ≤ u ^ 19 := by
    intro k
    have hU₁ := w920300.w138643.w101682 P m w371426.1 k
    have hU₂ := w920300.w138643.w101682 P m w463963.1 k
    have w742092 : u ^ 79 ≤ u := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
    have h1 := w340950.w860223 hU₁.1 hU₂.1 (hq k) (by linarith)
    have s1 : √(4 * u ^ 79) ≤ 2 * u ^ 39 := by
      rw [show (2 : ℝ) * u ^ 39 = √((2 * u ^ 39) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      apply Real.sqrt_le_sqrt
      have : u ^ 79 ≤ u ^ 78 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
      calc 4 * u ^ 79 ≤ 4 * u ^ 78 := by linarith
        _ = (2 * u ^ 39) ^ 2 := by ring
    have h2 : 4 * u ^ 79 * (((m + 1 : ℕ) : ℝ) * Real.log (((P : ℕ) ^ m : ℕ) : ℝ)) ≤ 8 * u ^ 77 := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      calc 4 * u ^ 79 * (((m : ℝ) + 1) * ((m : ℝ) * Real.log ((P : ℕ) : ℝ)))
          ≤ 4 * u ^ 79 * ((2 * sc.T) * sc.T) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) w418460 (mul_nonneg (Nat.cast_nonneg _) w011886)
              (by linarith)) (by positivity)
        _ = 8 * u ^ 77 := by linear_combination (8 * u ^ 77 * (sc.T * u + 1)) * w000959
    have w852125 : u ^ 39 ≤ u ^ 38 / 100 := by
      have : u ^ 39 = u ^ 38 * u := pow_succ u 38
      rw [this]
      nlinarith [pow_pos hu0 38]
    have w593315 : u ^ 77 ≤ u ^ 39 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have w119781 := h1.trans (add_le_add le_rfl h2)
    have w762211 : w357961.w080701.H (fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) - fun l => E₂ (k, l) o) ≤
        (u ^ 19) ^ 2 := by
      have : (u ^ 19) ^ 2 = u ^ 38 := by ring
      rw [this]
      refine w119781.trans ?_
      linarith [s1, w852125, w593315, pow_pos hu0 38]
    calc _ ≤ √((u ^ 19) ^ 2) := Real.sqrt_le_sqrt w762211
      _ = u ^ 19 := Real.sqrt_sq (by positivity)
  have w789970 : ∀ v : Fin 3, w920300.Filter.v599770 v ≤ 1 := by
    intro v
    fin_cases v <;> norm_num [w920300.Filter.v599770, w920300.Filter.A]
  have ht : ∀ v : Fin 3, 5 * ϖ * (w920300.Filter.v599770 v).toNNReal ≤ 5 * ϖ := fun v =>
    mul_le_of_le_one_right (by positivity) (Real.toNNReal_le_one.mpr (w789970 v))
  have w041845 : ∀ t : ℝ≥0, t ≤ 5 * ϖ → ∀ (i : Fin (m + 1)) (μ : ℝ),
      (t • v993865 m m (𝒥.indicator fun _ => (1 : ℝ≥0))) i 0 μ ≤ 5 * ϖ * m := by
    intro t ht' i μ
    have hγ : 𝒥.indicator (fun _ => (1 : ℝ≥0)) μ ≤ 1 := by
      by_cases h : μ ∈ 𝒥
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
    have hmi : ((m - (i : ℕ) : ℕ) : ℝ≥0) ≤ m := by exact_mod_cast Nat.sub_le _ _
    have hb : w883580.Cone.w398937 m (𝒥.indicator fun _ => (1 : ℝ≥0)) 0 μ ≤ 1 := by
      simp only [w883580.Cone.w398937]
      split_ifs
      · exact hγ
      · simp
    rw [w920300.w685658.w908951]
    calc ((t * ((m - (i : ℕ) : ℕ) : ℝ≥0)) • w883580.Cone.w398937 m (𝒥.indicator fun _ => (1 : ℝ≥0))) 0 μ
        = (t * ((m - (i : ℕ) : ℕ) : ℝ≥0)) * w883580.Cone.w398937 m (𝒥.indicator fun _ => (1 : ℝ≥0)) 0 μ := rfl
      _ ≤ (5 * ϖ) * m * 1 := by gcongr
      _ = 5 * ϖ * m := mul_one _
  have w360284 : ((w920300.Filter.w747023 (P : ℕ)).card : ℝ) ≤ 3 := by
    have : (w920300.Filter.w747023 (P : ℕ)).card ≤ 3 := by
      classical
      unfold w920300.Filter.w747023
      calc _ ≤ (Finset.univ : Finset (Fin 3)).card := by convert Finset.card_image_le
        _ = 3 := by simp
    exact_mod_cast this
  have key : dist (w211686 (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₁ (k, i) o))
      (w211686 (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₂ (k, i) o)) ≤
        3 * ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19)) := by
    have hc : 0 ≤ (κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19) := by positivity
    unfold w211686
    refine (w191077.w631275 _ _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19))
      fun x _ => ?_).trans ?_
    · refine (w340950.w377017 _ _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19) fun k _ => ?_).trans ?_
      · refine (w920300.w138643.w373999 P h7 m (w340950.w587658 w117811 le_rfl _)
          (fun i μ _ => w041845 _ (ht _) i μ) _ (w920300.w138643.w101682 P m w371426.1 k)
          (w920300.w138643.w101682 P m w463963.1 k)).trans ?_
        exact mul_le_mul_of_nonneg_left (hH k) (by positivity)
      · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right w360284 hc
  have w845218 : (ϖ : ℝ) ≠ 0 := by exact_mod_cast hϖ.ne'
  have w107972 : ((ϖ⁻¹ : ℝ≥0) : ℝ) * (3 * ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19))) =
      60 * (κ : ℝ) * m * u ^ 19 := by
    push_cast
    rw [show (ϖ : ℝ)⁻¹ * (3 * ((κ : ℝ) * (4 * (5 * (ϖ : ℝ) * m) * u ^ 19))) =
      ((ϖ : ℝ)⁻¹ * ϖ) * (60 * (κ : ℝ) * m * u ^ 19) by ring, inv_mul_cancel₀ w845218, one_mul]
  have w179759 : 60 * (κ : ℝ) * m * u ^ 19 ≤ 60 * u ^ 17 := by
    have w815056 : (κ : ℝ) * m ≤ sc.T * sc.T := mul_le_mul w544534 w459353 (by positivity) (by linarith)
    calc 60 * (κ : ℝ) * m * u ^ 19 = 60 * ((κ : ℝ) * m) * u ^ 19 := by ring
      _ ≤ 60 * (sc.T * sc.T) * u ^ 19 := by gcongr
      _ = 60 * u ^ 17 := by linear_combination (60 * u ^ 17 * (sc.T * u + 1)) * w000959
  have w671499 : 60 * u ^ 17 ≤ u / 2 := by
    have w306891 : u ^ 16 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have h2 : u ^ 2 ≤ 1 / 10000 := by nlinarith
    calc 60 * u ^ 17 = 60 * (u * u ^ 16) := by ring
      _ ≤ 60 * (u * u ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w306891 hu0.le) (by norm_num)
      _ ≤ 60 * (u * (1 / 10000)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hu0.le) (by norm_num)
      _ ≤ u / 2 := by linarith
  rw [w357961.w903466.v039638]
  calc ((ϖ⁻¹ : ℝ≥0) : ℝ) * dist _ _ ≤ ((ϖ⁻¹ : ℝ≥0) : ℝ) * (3 * ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19))) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 60 * (κ : ℝ) * m * u ^ 19 := w107972
    _ ≤ 60 * u ^ 17 := w179759
    _ ≤ u / 2 := w671499
    _ ≤ w648824.v670591 sc 4 / 2 := by linarith

end w920300.Filter.w114285
