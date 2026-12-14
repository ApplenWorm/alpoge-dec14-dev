module

public import P.M41889
public import P.M17872
public import P.M91135
public import P.M47271
public import P.M12678
public import P.M72443
public import P.M43617
public import P.M82767
public import P.M43210
public import P.M91076
public import P.M71721
public import P.M32731
public import P.M91008

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w421943

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w502244.w151795 w920300.w440283

theorem w060892 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {Θ : ℝ}
    {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {e : w561867 Pl w776805 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ}
    {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ},
    v724991 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t → w579524 c Θ sc h η (Fintype.card σ) → (m : ℝ) ≤ Θ →
    sc.T ^ c ≤ (t : ℝ) → w206157 a ν Hn wi →
    ∀ π, w918137 w sc ν a wi t (w858600 h η (w716736 A f) (e.up π)) (w858600 h η (w716736 A f) (e.lo π))
      (w858600 h η (w352927 e h η lam A f) (e.up π)) (w858600 h η (w352927 e h η lam A f) (e.lo π))
      (Θ * Real.sqrt η / 2) := by
  refine ⟨1, ?_⟩
  intro w sc h η m k₀ k₁ Θ σ Pl w776805 _ _ _ _ e f A q a k ν Hn J ϖ lam t wi hH w556666 w394628 w421401 w462405 π
  classical
  have w458178 : 0 < η := hH.w890138
  have w846707 : (0 : ℝ) < t := by exact_mod_cast hH.w162176
  have w767044 : 0 < h := lt_of_lt_of_le w846707 hH.w318159
  have w650868 : 1 ≤ Θ := by
    have w828013 : (3 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hH.w350050.1
    have w166399 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hl : 1 ≤ Real.log sc.T := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith
    linarith [w556666.w943696]
  have w387727 : η ≤ 1 := by
    have h1 := w556666.w551512
    have h2 : Θ ^ (-((1 : ℕ) : ℝ)) ≤ 1 := by
      rw [Nat.cast_one, Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ w650868
    linarith
  have w809222 : 3 ≤ k := hH.w354613
  have hA2 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.w904357
  have hsa : w849085 sc.n (w858600 h η (w716736 A f) (e.up π)) :=
    w650086 (w189047.w984150 (hH.ok _) h η) hH.w206267
  have w721173 : w849085 sc.n (w858600 h η (w716736 A f) (e.lo π)) :=
    w650086 (w189047.w984150 (hH.ok _) h η) hH.w206267
  have hX : w849085 sc.n (w858600 h η (w352927 e h η lam A f) (e.up π)) :=
    w650086 (w189047.w984150 (w904072 hH _) h η) hH.w206267
  have hY : w849085 sc.n (w858600 h η (w352927 e h η lam A f) (e.lo π)) :=
    w650086 (w189047.w984150 (w904072 hH _) h η) hH.w206267
  have hint : ∀ j μ, w858600 h η (w716736 A f) (e.lo π) j μ ≤ w858600 h η (w716736 A f) (e.up π) j μ ∧
      w858600 h η (w716736 A f) (e.up π) (j + 1) μ ≤ w858600 h η (w716736 A f) (e.lo π) j μ := by
    intro j μ
    rcases le_or_gt μ 0 with hμ | hμ
    · simp [w487108 _ hμ]
    · rw [w935335 _ _ hμ, w935335 _ _ hμ, w935335 _ _ hμ]
      obtain ⟨p1, p2⟩ := hH.w284285 π (⌈Real.log (μ / h) / η⌉ - 1)
      constructor
      · apply mul_le_mul_of_nonneg_left _ bot_le
        split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
      · apply mul_le_mul_of_nonneg_left _ bot_le
        split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  have w410650 : ∀ j μ, (t • w858600 h η (w716736 A f) (e.lo π)) j μ ≤ (t • w858600 h η (w716736 A f) (e.up π)) j μ ∧
      (t • w858600 h η (w716736 A f) (e.up π)) (j + 1) μ ≤ (t • w858600 h η (w716736 A f) (e.lo π)) j μ := by
    intro j μ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left (hint j μ).1 bot_le, mul_le_mul_of_nonneg_left (hint j μ).2 bot_le⟩
  have w328243 : ∀ j μ, (t • w858600 h η (w716736 A f) (e.up π)) j μ = (t • w858600 h η (w716736 A f) (e.lo π)) j μ ∨
      (2 * μ / k ≤ ((t • w858600 h η (w716736 A f) (e.up π)) j μ : ℝ) - (t • w858600 h η (w716736 A f) (e.lo π)) j μ ∧
        ((t • w858600 h η (w716736 A f) (e.up π)) j μ : ℝ) - (t • w858600 h η (w716736 A f) (e.lo π)) j μ ≤ μ) := by
    intro j μ
    rcases le_or_gt μ 0 with hμ | hμ
    · left; simp [w487108 _ hμ]
    simp only [Pi.smul_apply, smul_eq_mul, w935335 _ _ hμ]
    obtain ⟨p1, p2⟩ := hH.w284285 π (⌈Real.log (μ / h) / η⌉ - 1)
    by_cases hu : j < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1) <;>
      by_cases hl : j < f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1)
    · left; simp [hu, hl]
    · right
      have hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
          f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1) := by omega
      obtain ⟨-, w122094, w491374, -⟩ := w871858 hH π j hμ hD
      simp only [hu, hl, if_true, if_false, mul_one, mul_zero, NNReal.coe_mul, NNReal.coe_zero, sub_zero]
      have hA1 : (A : ℝ) ≤ 1 := by exact_mod_cast hH.w349825
      have w532320 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have w605702 : lam = k * (t : ℝ) := hH.w193262
      have w508921 : 16 * h ≤ lam := hH.w571296
      constructor
      · rw [div_le_iff₀ w532320]
        have : (t : ℝ) * A * k = A * lam := by rw [w605702]; ring
        rw [this]
        nlinarith
      · have : (t : ℝ) * A ≤ t := by nlinarith
        linarith [hH.w318159]
    · exfalso; omega
    · left; simp [hu, hl]
  obtain ⟨w418262, w944894, w250427⟩ := w394064 (k := k) (w491507 hsa t) (w491507 w721173 t) w410650 w328243
  have hfin : η / 4 * Real.sqrt (m * Real.log (2 * h / h)) + η / 4 * Real.sqrt (m * Real.log (2 * h / h)) ≤
      Θ * Real.sqrt η / 2 := by
    have w667311 : Real.log (2 * h / h) = Real.log 2 := by rw [mul_div_assoc, div_self w767044.ne', mul_one]
    rw [w667311]
    have w203211 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have w823810 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hsq : Real.sqrt (m * Real.log 2) ≤ Real.sqrt Θ :=
      Real.sqrt_le_sqrt (by nlinarith)
    have w018422 : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt w458178.le
    have w755122 : Real.sqrt Θ * Real.sqrt Θ = Θ := Real.mul_self_sqrt (by linarith)
    have w428549 : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr w387727
    have w996282 : 1 ≤ Real.sqrt Θ := Real.one_le_sqrt.mpr w650868
    have w108824 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg η
    have key : η * Real.sqrt Θ ≤ Θ * Real.sqrt η := by
      have hle : Real.sqrt η ≤ Real.sqrt Θ := le_trans w428549 w996282
      have e1 : η * Real.sqrt Θ = Real.sqrt η * (Real.sqrt η * Real.sqrt Θ) := by
        linear_combination (-Real.sqrt Θ) * w018422
      have e2 : Θ * Real.sqrt η = Real.sqrt Θ * (Real.sqrt η * Real.sqrt Θ) := by
        linear_combination (-Real.sqrt η) * w755122
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right hle (mul_nonneg w108824 (Real.sqrt_nonneg Θ))
    calc η / 4 * Real.sqrt (m * Real.log 2) + η / 4 * Real.sqrt (m * Real.log 2)
        = η * Real.sqrt (m * Real.log 2) / 2 := by ring
      _ ≤ η * Real.sqrt Θ / 2 := by gcongr
      _ ≤ Θ * Real.sqrt η / 2 := by linarith
  refine w764702 _ _ (by norm_num) _ fun P h7 => ?_
  intro E₁ E₂ hU w645393 ha0 _ z hz
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI := (w.core P).dense
  have hcone : ∀ (b : ℕ → ℝ → ℝ≥0) (E : w131897 → ZMod ((P : ℕ) ^ sc.n)),
      w.v439092 P sc.n b E = (w.core P).v133105 (w255659 (w.sys P h7) sc.n b E) := fun b E => by
    simp only [w178017.v439092, dif_pos h7]
  have w413384 : Function.Injective fun v => ((ν v : ℤ) : ZMod (P : ℕ)) := by
    intro v v' w920957
    apply w645393
    have := congrArg (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))) w920957
    simpa [map_intCast] using this
  have hNcard : (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))).card = k := by
    rw [Finset.card_image_of_injective _ (fun v v' w920957 => w413384 (OnePoint.coe_injective w920957))]
    simp
  have w745873 : ((a : ℕ) : ZMod (P : ℕ)) ≠ 0 := by
    intro h0
    apply ha0
    have := congrArg (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))) h0
    simpa [map_natCast] using this
  have w844436 : w369767 (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
      (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) := by
    have haU : IsUnit ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) := by
      have hnd : ¬ (P : ℕ) ∣ a := fun hd => w745873 ((ZMod.natCast_eq_zero_iff a P).2 hd)
      have hcop : Nat.Coprime a ((P : ℕ) ^ sc.n) :=
        Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd P.2).2 hnd).symm
      exact ⟨ZMod.unitOfCoprime a hcop, ZMod.coe_unitOfCoprime a hcop⟩
    have hg : IsUnit (!![((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)),
        ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) * ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) + 1; 0, 1]) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      simpa [Matrix.det_fin_two_of] using haU
    have h := (w352282.w374796 hU hg).v206528
    convert h using 1
    funext ω
    simp [v957874, Fin.sum_univ_two]
    ring
  have w315701 : w369767 E₂ := hU.snd
  have w525928 : ∀ v, z (((ν v : ℤ) : w637941 P) : OnePoint (w637941 P)) =
      (w.core P).v133105 (Cone.w372404 (w.sys P h7) sc.n (t • w858600 h η (w716736 A f) (e.up π))
        (t • w858600 h η (w716736 A f) (e.lo π)) E₁ E₂ (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
    intro v
    have hF := w202505 (p := (P : ℕ)) E₁ E₂ (ν v)
    have hL := Cone.w587673.w999350.w405995 hF hU
    rw [hz v, Cone.w685585 (w.sys P h7) (w491507 hsa t) (w491507 w721173 t)
      (fun m' μ _ => w410650 m' μ) hU hF, hcone, hcone, Cone.w524991 (w.sys P h7) hsa t hL.v206528,
      Cone.w524991 (w.sys P h7) w721173 t hL.snd, ← w903466.w658576, Core.w460046, Core.w046540]
  have w423081 := w618587 (w.core P) ν
    (fun u => Cone.w372404 (w.sys P h7) sc.n (t • w858600 h η (w716736 A f) (e.up π))
        (t • w858600 h η (w716736 A f) (e.lo π)) E₁ E₂ u) z w525928
    ((wi : ZMod (P : ℕ)) + ((a : ℕ) : ZMod (P : ℕ))⁻¹)
  have w167635 : ((((wi : ℤ) : w637941 P) + ((a : ℕ) : w637941 P)⁻¹ : w637941 P) : OnePoint (w637941 P)) =
      ((algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))
        ((wi : ZMod (P : ℕ)) + ((a : ℕ) : ZMod (P : ℕ))⁻¹) : AlgebraicClosure (ZMod (P : ℕ))) :
          OnePoint (AlgebraicClosure (ZMod (P : ℕ)))) := by
    simp [map_add, map_inv₀, map_intCast, map_natCast]
  have hcs := Cone.w094371 (w.sys P h7) w.w012600 (w491507 hsa t) (w491507 w721173 t)
    (fun i μ _ => w410650 i μ) (by rw [hNcard]; exact w809222) (fun m' μ _ => by rw [hNcard]; exact w328243 m' μ) hU
    (v724198.w873154 hU.1) (y := fun _ => (0 : (w.core P).W'.M.F)) (fun _ _ => w918122 _)
    (((wi : ZMod (P : ℕ)) + ((a : ℕ) : ZMod (P : ℕ))⁻¹ : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  simp only [w360789] at hcs
  rw [hNcard, show v812354 (P : ℕ) _ (fun _ => (0 : (w.core P).W'.M.F)) _ = 0 from w642899.w971349 _ _,
    w360789] at hcs
  rw [w167635, w423081, hcs, ← Core.w460046, smul_smul]
  have w666504 : ((k : ℝ≥0) * t)⁻¹ * (k : ℝ≥0) = t⁻¹ := by
    have w532320 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    field_simp
  rw [w666504, w119813 (w.sys P h7) w418262 w944894 (fun i μ _ => w250427 i μ) hU wi a w745873, w903466.w658576,
    ← Cone.w524991 (w.sys P h7) w418262 _ w844436, ← Cone.w524991 (w.sys P h7) w944894 _ w315701, hcone, hcone, ← Core.w046540,
    (w.core P).w188693.dist_eq]
  refine (w933315 _ _ _ _).trans (le_trans (add_le_add ?_ ?_) hfin)
  · exact w882645 (w.sys P h7) (w491507 w418262 _) hX w844436 w767044 (by linarith) (by linarith)
      (fun i μ => (w787222 hH π i μ).1) (fun i μ w713276 => (w787222 hH π i μ).2 w713276)
  · exact w882645 (w.sys P h7) (w491507 w944894 _) hY w315701 w767044 (by linarith) (by linarith)
      (fun i μ => (w020614 hH π i μ).1) (fun i μ w713276 => (w020614 hH π i μ).2 w713276)

end w920300.w502244.w421943
