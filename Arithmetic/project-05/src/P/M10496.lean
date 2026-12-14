module
public import P.M48614
public import P.M30125

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open NumberField Module w351061 Height w439130.V.v801307
open w439130.v896959 (w168457 w627752)
open Fintype (card)
open w439130.V.v801307.w220312 w439130.V.v801307.w206212 w439130.V.v801307.w162509
  w439130.V.v801307.w257557

private theorem w609511 {d k p c A w484718 H N w351312 w478857 w381524 w441057 cg w125023 w335936 cF : ℝ}
    (w579870 : 0 ≤ d) (w532320 : 0 ≤ k) (hp0 : 0 ≤ p) (hc0 : 0 ≤ c) (w671926 : 0 ≤ A) (w119855 : 1 ≤ H)
    (w702439 : d ≤ H) (w121855 : k ≤ H) (w487474 : p ≤ H) (w702812 : c ≤ H) (w184933 : A ≤ H) (w145640 : |w484718| ≤ H)
    (hN : 1000 * H ^ 5 ≤ N) (w856366 : w351312 = d * c + d * k * c + 2 * d)
    (w808414 : w478857 = 6 * d + 4 * A * d + 2 * d * c + 2 * p)
    (w487696 : w381524 = d * p * c + p + w478857 + A * w351312 + d * c) (hcU : w441057 = w381524 + 2 * d)
    (hcg : cg = d * w381524 + |w484718|) (w215843 : w125023 = 2 * d ^ 2 + 2 * d + cg + (1 + p))
    (hcM : w335936 = 2 * d ^ 2) (hcF : cF = 2 * d ^ 2 * (3 + 2 * A + A * p) + d) :
    w351312 ≤ N ∧ w478857 ≤ N ∧ w441057 ≤ N ∧ cg ≤ N ∧ w125023 ≤ N ∧ w335936 ≤ N ∧ cF ≤ N := by
  have H0 : 0 ≤ H := by linarith
  have hdc := mul_le_mul w702439 w702812 hc0 H0
  have hdk := mul_le_mul w702439 w121855 w532320 H0
  have w432336 := mul_le_mul hdk w702812 hc0 (mul_nonneg H0 H0)
  have w350140 := mul_le_mul w702439 w487474 hp0 H0
  have w170602 := mul_le_mul w350140 w702812 hc0 (mul_nonneg H0 H0)
  have w057948 := mul_le_mul w184933 w702439 w579870 H0
  have w626069 := mul_le_mul w184933 w487474 hp0 H0
  have w223204 := mul_le_mul w702439 w702439 w579870 H0
  have w909977 := mul_nonneg w579870 hc0
  have w428001 := mul_nonneg (mul_nonneg w579870 w532320) hc0
  have w055266 := mul_nonneg (mul_nonneg w579870 hp0) hc0
  have w859947 := mul_nonneg w671926 w579870
  have w515690 : w351312 ≤ H * H + H * H * H + 2 * H := by rw [w856366]; linarith
  have w155146 : 0 ≤ w351312 := by rw [w856366]; linarith
  have w941203 : 0 ≤ w478857 := by rw [w808414]; linarith
  have w606953 := mul_le_mul w184933 w515690 w155146 H0
  have w447293 : w381524 ≤ H * H * H + H + (8 * H + 6 * (H * H)) + H * (H * H + H * H * H + 2 * H) +
      H * H := by rw [w487696, w808414] at *; linarith
  have w715323 : 0 ≤ w381524 := by rw [w487696]; nlinarith
  have w961032 := mul_le_mul w702439 w447293 w715323 H0
  have hF : 3 + 2 * A + A * p ≤ 3 + 2 * H + H * H := by linarith
  have hdd' : d ^ 2 ≤ H * H := by rw [sq]; exact w223204
  have w418463 := mul_le_mul hdd' hF (by positivity) (mul_nonneg H0 H0)
  have h1 : 1 ≤ H ^ 5 := one_le_pow₀ w119855
  have h2 : H ≤ H ^ 5 := by simpa using pow_le_pow_right₀ w119855 (show 1 ≤ 5 by norm_num)
  have h3 : H ^ 2 ≤ H ^ 5 := pow_le_pow_right₀ w119855 (by norm_num)
  have h4 : H ^ 3 ≤ H ^ 5 := pow_le_pow_right₀ w119855 (by norm_num)
  have h5 : H ^ 4 ≤ H ^ 5 := pow_le_pow_right₀ w119855 (by norm_num)
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcU]; linarith
  · rw [hcg]; linarith
  · rw [w215843, hcg, sq]; linarith
  · rw [hcM, sq]; linarith
  · rw [hcF]; linarith

set_option maxHeartbeats 400000 in
theorem w350449 (hH : w291650) (hP : w041269) (hCD : w452771)
    {ζ φ : Type} [Fintype ζ] [Fintype φ] (d A N : ℕ) (C w484718 H : ℝ)
    (w885524 : ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : 𝓞 F) (m : ℤ),
      m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ w168457 y ≤ v023688 m + w484718 * w627752 F)
    (w119855 : 1 ≤ H) (w702439 : (d : ℝ) ≤ H) (w138752 : (card ζ : ℝ) ≤ H) (w186671 : (card φ : ℝ) ≤ H)
    (w184933 : (A : ℝ) ≤ H) (w618489 : C ≤ H) (w145640 : |w484718| ≤ H) (hN : 1000 * H ^ 5 ≤ N) :
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    w627752 F ≤ J → (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) →
    (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) → (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ w168457 (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f i ∧ w168457 (w f s i) ≤ ν) ∧
      (∀ f, w168457 (y f) ≤ ν' ∧ w168457 (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧
      w168457 U ≤ N * J ∧ M ≠ 0 ∧ w168457 M ≤ N * w627752 F ∧ w168457 μ ≤ N * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + w136331 β a b ≤ v023688 (Algebra.norm ℤ U) + N * w627752 F := by
  classical
  obtain ⟨k, hk⟩ : ∃ x : ℝ, x = Fintype.card ζ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ x : ℝ, x = Fintype.card φ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ x : ℝ, x = max C 0 := ⟨_, rfl⟩
  obtain ⟨w351312, w856366⟩ : ∃ x : ℝ, x = d * c + d * k * c + 2 * d := ⟨_, rfl⟩
  obtain ⟨w478857, w808414⟩ : ∃ x : ℝ, x = 6 * d + 4 * A * d + 2 * d * c + 2 * p := ⟨_, rfl⟩
  obtain ⟨w381524, w487696⟩ : ∃ x : ℝ, x = d * p * c + p + w478857 + A * w351312 + d * c := ⟨_, rfl⟩
  obtain ⟨w441057, hcU⟩ : ∃ x : ℝ, x = w381524 + 2 * d := ⟨_, rfl⟩
  obtain ⟨cg, hcg⟩ : ∃ x : ℝ, x = d * w381524 + |w484718| := ⟨_, rfl⟩
  obtain ⟨w125023, w215843⟩ : ∃ x : ℝ, x = 2 * d ^ 2 + 2 * d + cg + (1 + p) := ⟨_, rfl⟩
  obtain ⟨w335936, hcM⟩ : ∃ x : ℝ, x = 2 * d ^ 2 := ⟨_, rfl⟩
  obtain ⟨cF, hcF⟩ : ∃ x : ℝ, x = 2 * d ^ 2 * (3 + 2 * A + A * p) + d := ⟨_, rfl⟩
  have w152520 : 0 ≤ H := by linarith
  obtain ⟨w262353, w074894, w679236, w762611, w609671, hNM, hNF⟩ := w609511 (Nat.cast_nonneg d)
    (by rw [hk]; positivity) (by rw [hp]; positivity) (by rw [hc]; exact le_max_right _ _)
    (Nat.cast_nonneg A) w119855 w702439 (hk ▸ w138752) (hp ▸ w186671) (by rw [hc]; exact max_le w618489 w152520) w184933 w145640
    hN w856366 w808414 w487696 hcU hcg w215843 hcM hcF
  clear w119855 w138752 w186671 w184933 w618489 w145640 hN w152520
  intro F _ _ hd J z β a b w513829 hz hβ hzb hza
  subst hd
  have w110546 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have w372449 : (0 : ℝ) < finrank ℚ F := by linarith
  have w239942 : 1 ≤ w627752 F := (hH F).1
  have hJ1 : 1 ≤ J := w239942.trans w513829
  have w632629 : 0 ≤ J := by linarith
  have hc0 : 0 ≤ c := by rw [hc]; exact le_max_right _ _
  have w190810 : C ≤ c := by rw [hc]; exact le_max_left _ _
  have w532320 : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have : Nonempty φ := ⟨a v₀⟩
  have hp1 : 1 ≤ p := by rw [hp]; exact_mod_cast Fintype.card_pos
  have w671926 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = 2 * finrank ℚ F * w627752 F := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ x : ℝ, x = finrank ℚ F * c * J := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ x : ℝ, x = B + finrank ℚ F * k * c * J := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = 2 * δ + 2 * A * δ + 2 * B + Real.log (2 * Fintype.card φ) :=
    ⟨_, rfl⟩
  have w522544 : 0 ≤ δ := by rw [hδ]; exact mul_nonneg (by positivity) (by linarith)
  have w186339 : δ ≤ 2 * finrank ℚ F * J := by
    rw [hδ]; exact mul_le_mul_of_nonneg_left w513829 (by positivity)
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (mul_nonneg (by positivity) hc0) w632629
  have w703352 : 0 ≤ T - B := by rw [hT]; ring_nf; positivity
  have w236353 : 0 ≤ Real.log (2 * Fintype.card φ) := Real.log_nonneg (by rw [← hp]; linarith)
  have w474608 : Real.log (2 * Fintype.card φ) ≤ 2 * p * J := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * Fintype.card φ by rw [← hp]; linarith)
    rw [← hp] at h ⊢
    have := mul_le_mul_of_nonneg_left hJ1 (by linarith : (0 : ℝ) ≤ 2 * p)
    linarith
  have w597482 : 0 ≤ Y := by rw [hY]; positivity
  have w774704 : ∀ x : F, ht x ≤ c * J → ∀ v : InfinitePlace F, v x ≤ Real.exp B ∧ v x⁻¹ ≤ Real.exp B :=
    fun x hx v => by
      have h1 : (finrank ℚ F : ℝ) * ht x ≤ B := by
        rw [hB, mul_assoc]; exact mul_le_mul_of_nonneg_left hx (by positivity)
      exact ⟨(w988072 v x).trans (Real.exp_le_exp.mpr h1),
        (w031844 v x).trans (Real.exp_le_exp.mpr h1)⟩
  have w971392 : ∀ f, ht (β f) ≤ c * J := fun f => (hβ f).2.trans (mul_le_mul_of_nonneg_right w190810 w632629)
  have w100591 : ∀ f i, ht (z f i) ≤ c * J := fun f i =>
    (hz f i).trans (mul_le_mul_of_nonneg_right w190810 w632629)
  have w624338 : ∀ (v : InfinitePlace F) f, v (β f) ≤ Real.exp B := fun v f => (w774704 _ (w971392 f) v).1
  have w547065 : ∀ (v : InfinitePlace F) f, v (β f)⁻¹ ≤ Real.exp B := fun v f => (w774704 _ (w971392 f) v).2
  have w483633 : ∀ (v : InfinitePlace F) f i, v (z f i) ≤ Real.exp B := fun v f i =>
    (w774704 _ (w100591 f i) v).1
  have w935610 : ∀ f, ∑ i, ht (z f i) ≤ k * (c * J) := fun f => by
    calc ∑ i, ht (z f i) ≤ ∑ _i : ζ, c * J := Finset.sum_le_sum fun i _ => w100591 f i
      _ = k * (c * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
  obtain ⟨E, w773347, w076856, w741805, w928946⟩ := hCD F φ (fun f => (β f)⁻¹)
  have hEF : (E : F) ≠ 0 := by exact_mod_cast w076856.ne'
  have w173682 : ∀ x : F, ht x⁻¹ = ht x := fun x => by unfold ht; rw [logHeight₁_inv]
  have w138262 : Real.log E ≤ finrank ℚ F * (p * (c * J)) := by
    refine w741805.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∑ f, ht (β f)⁻¹ ≤ ∑ _f : φ, c * J :=
          Finset.sum_le_sum fun f _ => by rw [w173682]; exact w971392 f
      _ = p * (c * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
  have w171636 : 0 ≤ Real.log E := Real.log_nonneg (by exact_mod_cast w076856)
  choose I hI0 w337553 hIm using fun f => w218934 hH hCD (z f)
  have w276159 : ∀ f, (1 : ℝ) ≤ Ideal.absNorm (I f) := fun f => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI0 f)
  have w736468 : ∀ f, Real.log (Ideal.absNorm (I f)) ≤ finrank ℚ F * (finrank ℚ F * k * c * J) :=
    fun f => by
      calc _ ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z f i) := w337553 f
        _ ≤ (finrank ℚ F : ℝ) ^ 2 * (k * (c * J)) :=
            mul_le_mul_of_nonneg_left (w935610 f) (by positivity)
        _ = _ := by ring
  have w153368 : ∀ f, Real.log (Ideal.absNorm (I f)) / finrank ℚ F ≤ T - B := fun f => by
    rw [div_le_iff₀ w372449, hT]; linarith [w736468 f]
  choose n' w809579 w851140 w669754 using fun f => w375759 hP (I f) (hI0 f)
    (fun _ => Real.log (Ideal.absNorm (I f)) / finrank ℚ F)
    (le_of_eq (by rw [w658724]; field_simp))
  choose m hm0 hm hmN using fun f => hIm f (n' f) (w809579 f)
  choose n hnI w143865 hnb using fun f => w375759 hP (I f) (hI0 f)
    (fun v => if a v = f then T else T - B) (by
      calc Real.log (Ideal.absNorm (I f)) ≤ finrank ℚ F * (finrank ℚ F * k * c * J) := w736468 f
        _ = ∑ v : InfinitePlace F, (v.mult : ℝ) * (T - B) := by rw [w658724, hT]; ring
        _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (if a v = f then T else T - B) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by split_ifs <;> linarith)
            (Nat.cast_nonneg _))
  choose mt w071845 hmt w304271 using fun f => hIm f (n f) (hnI f)
  choose y hyI hy0 hyb using fun f => w375759 hP (⊤ : Ideal (𝓞 F)) top_ne_bot
    (fun v => if a v = f then Y else 0) (by
      rw [Ideal.absNorm_top, Nat.cast_one, Real.log_one]
      exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> linarith))
  have w453417 : ∀ v : InfinitePlace F, Real.exp (T - δ) ≤ v (n (a v) : F) := fun v => by
    have h := (hnb (a v) v).1; rw [← hδ] at h; simpa using h
  have w378321 : ∀ (v : InfinitePlace F) f, v (n f : F) ≤ Real.exp (T + δ) := fun v f => by
    have h := (hnb f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    split_ifs <;> linarith
  have w748001 : ∀ (v : InfinitePlace F) f, a v ≠ f → v (n f : F) ≤ Real.exp (T - B + δ) :=
      fun v f hf => by
    have h := (hnb f v).2; rw [← hδ] at h; simpa [hf] using h
  have w583994 : ∀ v : InfinitePlace F, Real.exp (Y - δ) ≤ v (y (a v) : F) := fun v => by
    have h := (hyb (a v) v).1; rw [← hδ] at h; simpa using h
  have w420407 : ∀ (v : InfinitePlace F) f, v (y f : F) ≤ Real.exp (Y + δ) := fun v f => by
    have h := (hyb f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    split_ifs <;> linarith
  have w096621 : ∀ (v : InfinitePlace F) f, f ≠ a v → v (y f : F) ≤ Real.exp δ := fun v f hf => by
    have h := (hyb f v).2; rw [← hδ] at h; simpa [Ne.symm hf] using h
  have w024985 : ∀ (v : InfinitePlace F) f, v (n' f : F) ≤ Real.exp (T - B + δ) := fun v f => by
    have h := (w669754 f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    linarith [w153368 f]
  obtain ⟨Θ, hΘ⟩ : ∃ x : F, x = ∑ f, (y f : F) * (n f : F) ^ A / β f := ⟨_, rfl⟩
  have w552982 : ∀ v : InfinitePlace F, 0 < v Θ ∧
      Y - δ + A * (T - δ) - Real.log 2 ≤ Real.log (v Θ) + Real.log (v (β (a v))) := fun v => by
    rw [hΘ]
    exact w910651 A (fun f => (y f : F)) (fun f => (n f : F)) β v (a v) Y T δ B
      (fun f => (hβ f).1)
      (w583994 v) (w453417 v) (fun f hf => w096621 v f hf) (w378321 v) (fun f => w624338 v f)
      (fun f => w547065 v f) hY
  have w423507 : Θ ≠ 0 := fun h => by
    have h1 := (w552982 v₀).1; rw [h, map_zero] at h1; exact lt_irrefl _ h1
  have hp0 : (0 : ℝ) < p := by linarith
  have w387602 : ∀ v : InfinitePlace F,
      v Θ ≤ Real.exp (Real.log p + (Y + δ) + A * (T + δ) + B) := fun v => by
    rw [hΘ]
    calc v (∑ f, (y f : F) * (n f : F) ^ A / β f) ≤ ∑ f, v ((y f : F) * (n f : F) ^ A / β f) :=
          v.1.sum_le _ _
      _ ≤ ∑ _f : φ, Real.exp (Y + δ) * Real.exp (T + δ) ^ A * Real.exp B :=
          Finset.sum_le_sum fun f _ => by
          rw [map_div₀, map_mul, map_pow, div_eq_mul_inv, ← map_inv₀]
          exact mul_le_mul (mul_le_mul (w420407 v f) (pow_le_pow_left₀ (apply_nonneg _ _) (w378321 v f) A)
            (pow_nonneg (apply_nonneg _ _) _) (Real.exp_pos _).le) (w547065 v f) (apply_nonneg _ _)
            (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hp]
          simp only [Real.exp_add, Real.exp_log hp0, Real.exp_nat_mul]
          ring
  have w390139 : ∀ v : InfinitePlace F,
      Real.exp (Y - δ + A * (T - δ) - Real.log 2 - B) ≤ v Θ := fun v => by
    have h := (w552982 v).2
    have h2 : Real.log (v (β (a v))) ≤ B := by
      rw [Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr (hβ (a v)).1)]; exact w624338 v (a v)
    rw [← Real.exp_log (w552982 v).1]
    exact Real.exp_le_exp.mpr (by linarith)
  have w886702 : ∀ f, (w773347 f : F) = E * (β f)⁻¹ := fun f => (w928946 f).1
  obtain ⟨L₀, w706792⟩ : ∃ x : 𝓞 F, x = ∑ f, y f * n f ^ A * w773347 f := ⟨_, rfl⟩
  have w996215 : (L₀ : F) = E * Θ := by
    rw [w706792, hΘ, Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    linear_combination (y f : F) * (n f : F) ^ A * w886702 f
  obtain ⟨w925012, w620509⟩ : ∃ x : φ → 𝓞 F, x = fun f => n' f ^ A * w773347 f := ⟨_, rfl⟩
  have w811207 : ∀ f, (w925012 f : F) = E * (n' f : F) ^ A / β f := fun f => by
    rw [w620509]; push_cast
    linear_combination (n' f : F) ^ A * w886702 f
  have w107758 : (L₀ : F) ≠ 0 := by rw [w996215]; exact mul_ne_zero hEF w423507
  have w440636 : L₀ ≠ 0 := fun h => w107758 (by rw [h]; simp)
  obtain ⟨w916375, w851368, w908377, w250799⟩ := w385561 L₀ w925012 w440636
  have w175293 : (1 : ℝ) ≤ Ideal.absNorm w916375 := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w851368)
  obtain ⟨w410407, htU⟩ : ∃ x : ℝ, x = Real.log (Ideal.absNorm w916375) / finrank ℚ F := ⟨_, rfl⟩
  have w697922 : (finrank ℚ F : ℝ) * w410407 = Real.log (Ideal.absNorm w916375) := by rw [htU]; field_simp
  have w130223 : 0 ≤ w410407 := by rw [htU]; exact div_nonneg (Real.log_nonneg w175293) w372449.le
  obtain ⟨U, w236978, w416294, w623420⟩ := w375759 hP w916375 w851368 (fun _ => w410407)
    (le_of_eq (by rw [w658724, w697922]))
  obtain ⟨M, g, μ, w646646, hMN, hrel⟩ := w250799 U w236978 w416294
  have w978846 : ∀ v : InfinitePlace F, v (U : F) ≤ Real.exp (w410407 + δ) := fun v => by
    have h := (w623420 v).2; rw [← hδ] at h; exact h
  have w123368 : ∀ v : InfinitePlace F, Real.exp (w410407 - δ) ≤ v (U : F) := fun v => by
    have h := (w623420 v).1; rw [← hδ] at h; exact h
  have w732912 : (U : F) ≠ 0 := by exact_mod_cast w416294
  have w313145 : ∀ v : InfinitePlace F, 0 < v (U : F) := fun v => InfinitePlace.pos_iff.mpr w732912
  have w126562 := w561220 hH w416294
  have w937668 : Real.log (Ideal.absNorm w916375) - finrank ℚ F * δ ≤ v023688 (Algebra.norm ℤ U) := by
    rw [w126562]
    calc Real.log (Ideal.absNorm w916375) - finrank ℚ F * δ =
          ∑ v : InfinitePlace F, (v.mult : ℝ) * (w410407 - δ) := by
          rw [w658724, mul_sub, w697922]
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          ((Real.le_log_iff_exp_le (w313145 v)).mpr (w123368 v)) (Nat.cast_nonneg _)
  have w329475 : v023688 (Algebra.norm ℤ U) ≤ Real.log (Ideal.absNorm w916375) + finrank ℚ F * δ := by
    rw [w126562]
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (w410407 + δ) := Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (w313145 v)).mpr (w978846 v))
            (Nat.cast_nonneg _)
      _ = _ := by rw [w658724, mul_add, w697922]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast w646646
  have w632390 : ∀ q : ℕ, 0 < q → v023688 (q : ℤ) = Real.log q := fun q hq => by
    unfold v023688
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hq)]
  have w260099 : Real.log M ≤ finrank ℚ F * δ := by
    have h1 : Real.log M + Real.log (Ideal.absNorm w916375) = v023688 (Algebra.norm ℤ U) := by
      rw [← Real.log_mul (by linarith) (by linarith), ← w873682 w416294]
      congr 1; exact_mod_cast hMN
    linarith
  have w566835 : w168457 (M : 𝓞 F) = Real.log M := by
    rw [← Int.cast_natCast, w337652 hH, w632390 M w646646]
  obtain ⟨m', hm'⟩ : ∃ x : ℤ, x = (Ideal.absNorm (Ideal.span {L₀}) : ℤ) := ⟨_, rfl⟩
  have w877815 : Ideal.absNorm (Ideal.span {L₀}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact w440636
  have w227465 : m' ≠ 0 := by rw [hm']; exact_mod_cast w877815
  choose g' w030202 w638531 using fun f => w885524 F rfl (g f) m' w227465
  choose w219224 w058584 using w030202
  obtain ⟨w809109, w916902⟩ : L₀ ∣ (m' : 𝓞 F) := by
    rw [hm', Int.cast_natCast]; exact Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _)
  obtain ⟨μ', hμ'⟩ : ∃ x : 𝓞 F, x = μ + w809109 * ∑ f, w219224 f * w925012 f := ⟨_, rfl⟩
  have w881007 : (M : 𝓞 F) * L₀ = U * (∑ f, g' f * w925012 f + μ' * L₀) := by
    have hsum : ∑ f, g f * w925012 f = ∑ f, g' f * w925012 f + (m' : 𝓞 F) * ∑ f, w219224 f * w925012 f := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      linear_combination w925012 f * w058584 f
    rw [hμ']
    linear_combination hrel + U * hsum + U * (∑ f, w219224 f * w925012 f) * w916902
  have w844770 : (M : F) * L₀ = U * (∑ f, (g' f : F) * w925012 f + μ' * L₀) := by exact_mod_cast w881007
  have w800614 : Real.log p ≤ p * J := by
    have h := Real.log_le_sub_one_of_pos hp0
    have := mul_le_mul_of_nonneg_left hJ1 hp0.le
    linarith
  have w221587 : 0 ≤ T + δ := by linarith
  have w854187 : 0 ≤ Y + δ := by linarith
  have w582487 : (A : ℝ) * δ ≤ A * (2 * finrank ℚ F * J) := mul_le_mul_of_nonneg_left w186339 w671926
  have w815150 : T + δ ≤ w351312 * J := by rw [w856366, hT, hB]; linarith [w186339]
  have w191828 : Y + δ ≤ w478857 * J := by rw [w808414, hY, hB]; linarith [w186339, w582487, w474608]
  obtain ⟨w146188, w740422⟩ :
      ∃ x : ℝ, x = Real.log E + (Real.log p + (Y + δ) + A * (T + δ) + B) := ⟨_, rfl⟩
  have w255822 : w146188 ≤ w381524 * J := by
    have h1 : (A : ℝ) * (T + δ) ≤ A * (w351312 * J) := mul_le_mul_of_nonneg_left w815150 w671926
    rw [w740422, w487696]; linarith [w138262, w800614, w191828, h1, hB]
  have w843637 : 0 ≤ w146188 := by
    have := mul_nonneg w671926 w221587; rw [w740422]; linarith [Real.log_nonneg hp1]
  have w960514 : ∀ v : InfinitePlace F, v (E : F) ≤ Real.exp (Real.log E) := fun v => by
    have h := w825967 hH v ((E : ℤ) : 𝓞 F)
    rw [w337652 hH, w632390 E w076856] at h
    simpa using h
  have w775071 : w168457 L₀ ≤ w146188 := w440727 hH L₀ w843637 fun v => by
    rw [w996215, map_mul, w740422, Real.exp_add]
    exact mul_le_mul (w960514 v) (w387602 v) (apply_nonneg _ _) (Real.exp_pos _).le
  have w880401 : Real.log (Ideal.absNorm (Ideal.span {L₀})) ≤ finrank ℚ F * w146188 := by
    rw [w873682 w440636]
    exact (w047811 hH L₀).trans (mul_le_mul_of_nonneg_left w775071 w372449.le)
  have w022203 : w410407 ≤ w146188 := by
    have h1 : Ideal.absNorm w916375 ≤ Ideal.absNorm (Ideal.span {L₀}) :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero w877815)
        ⟨Ideal.absNorm (Ideal.span (Set.range fun o : Option φ => Option.elim o L₀ w925012)),
          by rw [← w908377, mul_comm]⟩
    have h2 : Real.log (Ideal.absNorm w916375) ≤ Real.log (Ideal.absNorm (Ideal.span {L₀})) :=
      Real.log_le_log (by linarith) (by exact_mod_cast h1)
    rw [htU, div_le_iff₀ w372449]; linarith
  have w817497 : w168457 U ≤ w441057 * J := by
    have h := w440727 hH U (by linarith : 0 ≤ w146188 + δ) fun v =>
      (w978846 v).trans (Real.exp_le_exp.mpr (by linarith))
    rw [hcU]; linarith [w255822, w186339]
  have w572143 : v023688 m' = Real.log (Ideal.absNorm (Ideal.span {L₀})) := by
    rw [hm']; exact w632390 _ (Nat.pos_of_ne_zero w877815)
  have w758883 : ∀ f, w168457 (g' f) ≤ cg * J := fun f => by
    have h1 := w638531 f
    have h2 : w484718 * w627752 F ≤ |w484718| * J :=
      (mul_le_mul_of_nonneg_right (le_abs_self w484718) (by linarith)).trans
      (mul_le_mul_of_nonneg_left w513829 (abs_nonneg _))
    have h3 : (finrank ℚ F : ℝ) * w146188 ≤ finrank ℚ F * (w381524 * J) :=
      mul_le_mul_of_nonneg_left w255822 w372449.le
    rw [w572143] at h1; rw [hcg]; linarith [w880401]
  have w234986 : 0 ≤ cg * J := (w596325 hH (g' (a v₀))).trans (w758883 (a v₀))
  have w502249 : ∀ (v : InfinitePlace F) f, v ((w925012 f : F) / L₀) ≤ 1 := fun v f => by
    have w409617 := (hβ f).1
    rw [w811207, w996215]
    have e : E * (n' f : F) ^ A / β f / (E * Θ) = (n' f : F) ^ A * (β f)⁻¹ * Θ⁻¹ := by field_simp
    rw [e, map_mul, map_mul, map_pow, map_inv₀, map_inv₀]
    have h1 : v (n' f : F) ^ A ≤ Real.exp (A * (T - B + δ)) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (apply_nonneg _ _) (w024985 v f) A
    have h2 : (v (β f))⁻¹ ≤ Real.exp B := by rw [← map_inv₀]; exact w547065 v f
    have h3 : (v Θ)⁻¹ ≤ Real.exp (-(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
      rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) (w390139 v)
    have h4 : A * (T - B + δ) + B + -(Y - δ + A * (T - δ) - Real.log 2 - B) ≤ 0 := by
      have w667311 : Real.log 2 ≤ Real.log (2 * Fintype.card φ) :=
        Real.log_le_log two_pos (by rw [← hp]; linarith)
      have hAB : 0 ≤ (A : ℝ) * B := mul_nonneg w671926 hB0
      rw [hY]; linarith
    calc v (n' f : F) ^ A * (v (β f))⁻¹ * (v Θ)⁻¹ ≤
          Real.exp (A * (T - B + δ)) * Real.exp B *
            Real.exp (-(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
          gcongr
      _ = Real.exp (A * (T - B + δ) + B + -(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr h4
  have w552281 : (μ' : F) = (M : F) / U - ∑ f, (g' f : F) * ((w925012 f : F) / L₀) := by
    have e : ∑ f, (g' f : F) * ((w925012 f : F) / L₀) = (∑ f, (g' f : F) * w925012 f) / L₀ := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun f _ => (mul_div_assoc _ _ _).symm
    rw [e]; field_simp; linear_combination -w844770
  have w230514 : ∀ v : InfinitePlace F, v (M : F) ≤ Real.exp (finrank ℚ F * δ) := fun v => by
    have h := w825967 hH v (M : 𝓞 F)
    rw [w566835] at h
    have h' : v (M : F) ≤ Real.exp (Real.log M) := by simpa using h
    exact h'.trans (Real.exp_le_exp.mpr w260099)
  have w030812 : (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J + (1 + p) * J =
      w125023 * J := by
    rw [w215843]; ring
  have w832212 : ∀ v : InfinitePlace F, v (μ' : F) ≤ Real.exp (w125023 * J) := fun v => by
    rw [w552281]
    have hsub : v ((M : F) / U - ∑ f, (g' f : F) * ((w925012 f : F) / L₀)) ≤
        v ((M : F) / U) + v (∑ f, (g' f : F) * ((w925012 f : F) / L₀)) := by
      calc v ((M : F) / U - ∑ f, (g' f : F) * ((w925012 f : F) / L₀)) =
            v.1 ((M : F) / U + -∑ f, (g' f : F) * ((w925012 f : F) / L₀)) := by
            rw [InfinitePlace.coe_apply, sub_eq_add_neg]
        _ ≤ v.1 ((M : F) / U) + v.1 (-∑ f, (g' f : F) * ((w925012 f : F) / L₀)) := v.1.add_le _ _
        _ = _ := by rw [AbsoluteValue.map_neg]; rfl
    have hMU : v ((M : F) / U) ≤ Real.exp (finrank ℚ F * δ + δ) := by
      rw [map_div₀, div_eq_mul_inv, Real.exp_add]
      have h1 : (v (U : F))⁻¹ ≤ Real.exp δ := by
        calc (v (U : F))⁻¹ ≤ (Real.exp (w410407 - δ))⁻¹ := inv_anti₀ (Real.exp_pos _) (w123368 v)
          _ = Real.exp (δ - w410407) := by rw [← Real.exp_neg]; congr 1; ring
          _ ≤ Real.exp δ := Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul (w230514 v) h1 (inv_nonneg.mpr (apply_nonneg _ _)) (Real.exp_pos _).le
    have hS : v (∑ f, (g' f : F) * ((w925012 f : F) / L₀)) ≤ p * Real.exp (cg * J) := by
      calc v (∑ f, (g' f : F) * ((w925012 f : F) / L₀)) ≤ ∑ f, v ((g' f : F) * ((w925012 f : F) / L₀)) :=
            v.1.sum_le _ _
        _ ≤ ∑ _f : φ, Real.exp (cg * J) := Finset.sum_le_sum fun f _ => by
            rw [map_mul]
            calc v (g' f : F) * v ((w925012 f : F) / L₀) ≤ Real.exp (cg * J) * 1 :=
                  mul_le_mul ((w825967 hH v (g' f)).trans (Real.exp_le_exp.mpr (w758883 f)))
                    (w502249 v f) (apply_nonneg _ _) (Real.exp_pos _).le
              _ = _ := mul_one _
        _ = p * Real.exp (cg * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
    have w190203 : 0 ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by positivity
    have ha : (finrank ℚ F : ℝ) * δ + δ ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by
      have := mul_le_mul_of_nonneg_left w186339 w372449.le; linarith
    have e1 : Real.exp (finrank ℚ F * δ + δ) ≤
        Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) :=
      Real.exp_le_exp.mpr (by linarith)
    have e2 : Real.exp (cg * J) ≤
        Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) :=
      Real.exp_le_exp.mpr (by linarith)
    have w694113 := mul_le_mul_of_nonneg_left e2 hp0.le
    have hp' : 1 + p ≤ Real.exp ((1 + p) * J) :=
      (by linarith [Real.add_one_le_exp p] : 1 + p ≤ Real.exp p).trans (Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left hJ1 (by linarith : (0 : ℝ) ≤ 1 + p); linarith))
    calc _ ≤ v ((M : F) / U) + v (∑ f, (g' f : F) * ((w925012 f : F) / L₀)) := hsub
      _ ≤ Real.exp (finrank ℚ F * δ + δ) + p * Real.exp (cg * J) := add_le_add hMU hS
      _ ≤ (1 + p) * Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) := by
          linarith
      _ ≤ Real.exp ((1 + p) * J) *
            Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) :=
          mul_le_mul_of_nonneg_right hp' (Real.exp_pos _).le
      _ = Real.exp (w125023 * J) := by rw [← Real.exp_add, ← w030812]; congr 1; ring
  have w450808 : 0 ≤ w125023 * J := by
    rw [← w030812]
    have : 0 ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by positivity
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + p) w632629
    linarith
  have w418460 : ∀ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      finrank ℚ F * δ := fun f => by
    have w800334 : (n' f : F) ≠ 0 := by exact_mod_cast w851140 f
    have w679712 : Ideal.absNorm (Ideal.span {n' f}) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact w851140 f
    have w194011 : Ideal.absNorm (Ideal.span (Set.range (m f))) ≠ 0 := fun h =>
      w679712 (by rw [← hmN f, h, zero_mul])
    have w280082 : Ideal.absNorm (I f) ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI0 f
    have h1 : Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) +
        Real.log (Ideal.absNorm (I f)) =
        v023688 (Algebra.norm ℤ (n' f)) := by
      rw [← Real.log_mul (by exact_mod_cast w194011) (by exact_mod_cast w280082),
        ← w873682 (w851140 f)]
      congr 1; exact_mod_cast hmN f
    have h2 : v023688 (Algebra.norm ℤ (n' f)) ≤ Real.log (Ideal.absNorm (I f)) + finrank ℚ F * δ := by
      rw [w561220 hH (w851140 f)]
      calc _ ≤ ∑ v : InfinitePlace F,
            (v.mult : ℝ) * (Real.log (Ideal.absNorm (I f)) / finrank ℚ F + δ) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
              ((Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr w800334)).mpr
                (by have h := (w669754 f v).2; rw [← hδ] at h; exact h)) (Nat.cast_nonneg _)
        _ = _ := by rw [w658724, mul_add]; congr 1; field_simp
    linarith
  have hfin := w039206 A z β a b hzb (fun f => (hβ f).1) Θ E w423507 hEF n' w851140 m hm0 hm
    L₀ w925012 w996215 w811207 w916375 w908377
  have hinf : (finrank ℚ F : ℝ) * (Y - δ + A * (T - δ) - Real.log 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v Θ) + Real.log (v (β (a v)))) := by
    rw [← w658724]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (w552982 v).2 (Nat.cast_nonneg _)
  have w492108 : (A : ℝ) * ∑ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      A * (p * (finrank ℚ F * δ)) := by
    apply mul_le_mul_of_nonneg_left _ w671926
    calc _ ≤ ∑ _f : φ, (finrank ℚ F : ℝ) * δ := Finset.sum_le_sum fun f _ => w418460 f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
  have w036682 : 3 * (finrank ℚ F : ℝ) * δ + 2 * A * finrank ℚ F * δ + A * (p * (finrank ℚ F * δ)) +
      finrank ℚ F * Real.log 2 ≤ N * w627752 F := by
    have h1 : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F * w627752 F :=
      mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos two_pos).trans (by linarith))
        w372449.le
    have h2 : cF * w627752 F ≤ N * w627752 F := mul_le_mul_of_nonneg_right hNF (by linarith)
    rw [hcF] at h2; rw [hδ]; linarith [h1, h2]
  refine ⟨fun f s => cond s (n f) (n' f), fun f s i => cond s (mt f (some i)) (m f (some i)),
    y, g', U,
    (M : 𝓞 F), μ', T + δ, Y + δ, ?_, ?_, w815150.trans (mul_le_mul_of_nonneg_right w262353 w632629),
    w191828.trans (mul_le_mul_of_nonneg_right w074894 w632629), w416294,
    w817497.trans (mul_le_mul_of_nonneg_right w679236 w632629),
    ?_, ?_, (w440727 hH μ' w450808 w832212).trans (mul_le_mul_of_nonneg_right w609671 w632629),
    ?_, ?_, ?_⟩
  · intro f s
    cases s <;> simp only [Bool.cond_false, Bool.cond_true]
    · refine ⟨w851140 f, ?_, fun i => ⟨hm f i, ?_⟩⟩
      · exact w440727 hH _ w221587 fun v =>
          (w024985 v f).trans (Real.exp_le_exp.mpr (by linarith))
      · exact w440727 hH _ w221587 fun v => by
          rw [hm f i, map_mul]
          calc v (n' f : F) * v (z f i) ≤ Real.exp (T - B + δ) * Real.exp B :=
                mul_le_mul (w024985 v f) (w483633 v f i) (apply_nonneg _ _) (Real.exp_pos _).le
            _ = Real.exp (T + δ) := by rw [← Real.exp_add]; congr 1; ring
    · refine ⟨w143865 f, ?_, fun i => ⟨hmt f i, ?_⟩⟩
      · exact w440727 hH _ w221587 fun v => w378321 v f
      · exact w440727 hH _ w221587 fun v => by
          rw [hmt f i, map_mul]
          by_cases hav : a v = f
          · calc v (n f : F) * v (z f i) ≤ Real.exp (T + δ) * 1 :=
                  mul_le_mul (w378321 v f) (by rw [← hav]; exact hza v i) (apply_nonneg _ _)
                    (Real.exp_pos _).le
              _ = _ := mul_one _
          · calc v (n f : F) * v (z f i) ≤ Real.exp (T - B + δ) * Real.exp B :=
                  mul_le_mul (w748001 v f hav) (w483633 v f i) (apply_nonneg _ _) (Real.exp_pos _).le
              _ = Real.exp (T + δ) := by rw [← Real.exp_add]; congr 1; ring
  · intro f
    exact ⟨w440727 hH _ w854187 fun v => w420407 v f,
      (w758883 f).trans (mul_le_mul_of_nonneg_right w762611 w632629)⟩
  · intro h
    have h' : ((M : 𝓞 F) : F) = 0 := by rw [h]; simp
    have : (M : F) = 0 := by simpa using h'
    exact absurd this (by exact_mod_cast w646646.ne')
  · rw [w566835]
    calc Real.log M ≤ finrank ℚ F * δ := w260099
      _ = w335936 * w627752 F := by rw [hcM, hδ]; ring
      _ ≤ N * w627752 F := mul_le_mul_of_nonneg_right hNM (by linarith)
  · simp only [Bool.cond_true]; rw [← hΘ]; exact w423507
  · simp only [Bool.cond_true, Bool.cond_false]
    rw [← hΘ]
    have h := w844770
    rw [w996215] at h
    simp only [w811207] at h
    have hs : ∑ f, (g' f : F) * (E * (n' f : F) ^ A / β f) =
        E * ∑ f, (g' f : F) * (n' f : F) ^ A / β f := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
    rw [hs] at h
    push_cast
    apply mul_left_cancel₀ hEF
    linear_combination h
  · linarith [hfin, hinf, w492108, w937668, w036682]


end w439130.V.w618655.v477383
