module
public import P.M64160
public import P.M93584
public import P.M30001

@[expose] public section

noncomputable section
namespace w387988.w898504.w363232
open Finset Real NumberField IsDedekindDomain Module w439130.V.w618655 w387988.w898504.w413035
open scoped Classical

private theorem w283039 {K : Type} [Field K] [NumberField K]
    (cls : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (m : HeightOneSpectrum (𝓞 K) → Finset K → ℤ) (K₁ : ℝ) (R₀ : ℕ)
    (w713276 : ∀ Γ ∈ cls, Γ.Nonempty ∧ (0 : K) ∉ Γ) (w169137 : ∀ Γ, 0 ≤ wt Γ) (w886841 : ∑ Γ ∈ cls, wt Γ = 1)
    (w394419 : ∀ Γ ∈ cls, ∀ c ∈ Γ, ∀ c' ∈ Γ, (∀ q ∉ S, v121985 q c = v121985 q c') ∧ ∀ w : InfinitePlace K, w c < 2 * w c')
    (hm : ∀ q ∈ S, ∑ Γ ∈ cls, wt Γ * (∑ c ∈ Γ, |(v121985 q c : ℝ) - m q Γ|) / #Γ ≤ K₁ * Δ q) :
    ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, v818239 (c / c₀)) / (#Γ : ℝ) ^ 2 ≤
      Real.log 2 + 2 * K₁ * ((∑ q ∈ S, (Δ q : ℝ) * w370835 q) / finrank ℚ K) := by
  set d : ℝ := (finrank ℚ K : ℝ) with w760176
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  have w463900 : ∀ q : HeightOneSpectrum (𝓞 K), 0 ≤ w370835 q := fun q => Real.log_natCast_nonneg _
  set g : Finset K → K → ℝ := fun Γ c => ∑ q ∈ S, w370835 q * |(v121985 q c : ℝ) - m q Γ| with w697879
  have w043565 : ∀ Γ : Finset K, (∑ c ∈ Γ, g Γ c) / #Γ =
      ∑ q ∈ S, w370835 q * ((∑ c ∈ Γ, |(v121985 q c : ℝ) - m q Γ|) / #Γ) := by
    intro Γ
    rw [w697879]
    simp only
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_sum, mul_div_assoc]
  have w205491 : ∀ Γ ∈ cls, (∑ c₀ ∈ Γ, ∑ c ∈ Γ, v818239 (c / c₀)) / (#Γ : ℝ) ^ 2 ≤
      Real.log 2 + 2 * (∑ q ∈ S, w370835 q * ((∑ c ∈ Γ, |(v121985 q c : ℝ) - m q Γ|) / #Γ)) / d := by
    intro Γ hΓ
    obtain ⟨w880138, h0⟩ := w713276 Γ hΓ
    have hn : (0 : ℝ) < #Γ := by exact_mod_cast w880138.card_pos
    have w286148 : ∀ c₀ ∈ Γ, ∀ c ∈ Γ, v818239 (c / c₀) ≤ Real.log 2 + (g Γ c + g Γ c₀) / d := by
      intro c₀ hc₀ c hc
      have h := w709830 K S c₀ c (fun h => h0 (h ▸ hc₀)) (fun h => h0 (h ▸ hc)) (w394419 Γ hΓ c₀ hc₀ c hc).1
        (w394419 Γ hΓ c hc c₀ hc₀).2
      rw [← w760176] at h
      refine h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hd.le))
      rw [w697879]
      simp only
      rw [← sum_add_distrib]
      refine sum_le_sum fun q _ => ?_
      have := abs_sub_le (v121985 q c : ℝ) (m q Γ) (v121985 q c₀)
      rw [abs_sub_comm (m q Γ : ℝ)] at this
      nlinarith [w463900 q]
    have hsum : ∑ c₀ ∈ Γ, ∑ c ∈ Γ, v818239 (c / c₀) ≤
        ∑ c₀ ∈ Γ, ∑ c ∈ Γ, (Real.log 2 + (g Γ c + g Γ c₀) / d) :=
      sum_le_sum fun c₀ hc₀ => sum_le_sum fun c hc => w286148 c₀ hc₀ c hc
    have hcomp : ∑ c₀ ∈ Γ, ∑ c ∈ Γ, (Real.log 2 + (g Γ c + g Γ c₀) / d) =
        (#Γ : ℝ) ^ 2 * Real.log 2 + 2 * #Γ * (∑ c ∈ Γ, g Γ c) / d := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, div_eq_mul_inv, ← sum_mul, ← mul_sum]
      ring
    rw [← w043565, div_le_iff₀ (by positivity)]
    have : (Real.log 2 + 2 * ((∑ c ∈ Γ, g Γ c) / #Γ) / d) * (#Γ : ℝ) ^ 2 =
        (#Γ : ℝ) ^ 2 * Real.log 2 + 2 * #Γ * (∑ c ∈ Γ, g Γ c) / d := by
      field_simp
    linarith
  calc ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, v818239 (c / c₀)) / (#Γ : ℝ) ^ 2
      ≤ ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (Real.log 2 +
          2 * (∑ q ∈ S, w370835 q * ((∑ c ∈ Γ, |(v121985 q c : ℝ) - m q Γ|) / #Γ)) / d) := by
        refine sum_le_sum fun Γ hΓ => ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (w205491 Γ (mem_filter.1 hΓ).1) (w169137 Γ)
    _ ≤ ∑ Γ ∈ cls, wt Γ * (Real.log 2 +
          2 * (∑ q ∈ S, w370835 q * ((∑ c ∈ Γ, |(v121985 q c : ℝ) - m q Γ|) / #Γ)) / d) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Γ _ _ => mul_nonneg (w169137 Γ) ?_
        have : 0 ≤ ∑ q ∈ S, w370835 q * ((∑ c ∈ Γ, |(v121985 q c : ℝ) - m q Γ|) / #Γ) :=
          sum_nonneg fun q _ => mul_nonneg (w463900 q) (div_nonneg (sum_nonneg fun c _ => abs_nonneg _)
            (Nat.cast_nonneg _))
        have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        positivity
    _ = Real.log 2 + 2 * (∑ q ∈ S, w370835 q * ∑ Γ ∈ cls, wt Γ * (∑ c ∈ Γ, |(v121985 q c : ℝ) - m q Γ|) / #Γ) / d := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, w886841, one_mul]
        congr 1
        have e : ∀ Γ ∈ cls, wt Γ * (2 * (∑ q ∈ S, w370835 q * ((∑ c ∈ Γ, |(v121985 q c : ℝ) - m q Γ|) / #Γ)) / d) =
            2 * (∑ q ∈ S, w370835 q * (wt Γ * (∑ c ∈ Γ, |(v121985 q c : ℝ) - m q Γ|) / #Γ)) / d := by
          intro Γ _
          rw [show ∑ q ∈ S, w370835 q * (wt Γ * (∑ c ∈ Γ, |(v121985 q c : ℝ) - m q Γ|) / #Γ) =
              wt Γ * ∑ q ∈ S, w370835 q * ((∑ c ∈ Γ, |(v121985 q c : ℝ) - m q Γ|) / #Γ) from by
            rw [mul_sum]; exact sum_congr rfl fun q _ => by ring]
          ring
        rw [sum_congr rfl e, ← sum_div, ← mul_sum, sum_comm]
        simp_rw [← mul_sum]
    _ ≤ Real.log 2 + 2 * (∑ q ∈ S, w370835 q * (K₁ * Δ q)) / d := by
        gcongr with q hq
        · exact w463900 q
        · exact hm q hq
    _ = Real.log 2 + 2 * K₁ * ((∑ q ∈ S, (Δ q : ℝ) * w370835 q) / finrank ℚ K) := by
        simp only [mul_sum, sum_div]
        congr 1
        exact sum_congr rfl fun q _ => by ring

private theorem w850898 {K : Type} [Field K] [NumberField K] (Γ : Finset K) (H : ℝ) (M : ℕ)
    (hH : 0 ≤ H) (h0 : (0 : K) ∉ Γ) (w713276 : Γ.Nonempty)
    (hM : ∀ U : Finset K, (∀ x ∈ U, v818239 x ≤ H) → #U ≤ M) (hΓ : 2 * M ≤ #Γ) :
    H / 2 ≤ (∑ c₀ ∈ Γ, ∑ c ∈ Γ, v818239 (c / c₀)) / (#Γ : ℝ) ^ 2 := by
  have hg : ∀ x : K, 0 ≤ v818239 x := fun x => div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have w998829 : (0 : ℝ) < #Γ := by exact_mod_cast w713276.card_pos
  have key : ∀ c₀ ∈ Γ, (#Γ : ℝ) * H / 2 ≤ ∑ c ∈ Γ, v818239 (c / c₀) := by
    intro c₀ hc₀
    have w654677 : c₀ ≠ 0 := fun h => h0 (h ▸ hc₀)
    have w740289 : #(Γ.filter fun c => v818239 (c / c₀) ≤ H) ≤ M := by
      have hinj : Set.InjOn (fun c => c / c₀) (Γ.filter fun c => v818239 (c / c₀) ≤ H : Set K) := by
        intro x _ y _ hxy
        simpa [div_left_inj' w654677] using hxy
      rw [← card_image_of_injOn hinj]
      apply hM
      intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
      exact (mem_filter.1 hc).2
    have hsplit := card_filter_add_card_filter_not (s := Γ) (fun c => v818239 (c / c₀) ≤ H)
    have w657095 : ((#Γ : ℝ) - M) * H ≤ ∑ c ∈ Γ with ¬ v818239 (c / c₀) ≤ H, v818239 (c / c₀) := by
      have h1 : ∑ c ∈ Γ with ¬ v818239 (c / c₀) ≤ H, H ≤ ∑ c ∈ Γ with ¬ v818239 (c / c₀) ≤ H, v818239 (c / c₀) :=
        sum_le_sum fun c hc => le_of_lt (not_le.1 (mem_filter.1 hc).2)
      rw [sum_const, nsmul_eq_mul] at h1
      have h2 : (#Γ : ℝ) - M ≤ #(Γ.filter fun c => ¬ v818239 (c / c₀) ≤ H) := by
        have e1 : (#Γ : ℝ) = #(Γ.filter fun c => v818239 (c / c₀) ≤ H) + #(Γ.filter fun c => ¬ v818239 (c / c₀) ≤ H) := by
          exact_mod_cast hsplit.symm
        have e2 : (#(Γ.filter fun c => v818239 (c / c₀) ≤ H) : ℝ) ≤ M := by exact_mod_cast w740289
        linarith
      nlinarith
    have w220781 : ∑ c ∈ Γ with ¬ v818239 (c / c₀) ≤ H, v818239 (c / c₀) ≤ ∑ c ∈ Γ, v818239 (c / c₀) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ => hg _
    have hM2 : (2 * M : ℝ) ≤ #Γ := by exact_mod_cast hΓ
    nlinarith
  have w264725 : (#Γ : ℝ) * (#Γ * H / 2) ≤ ∑ c₀ ∈ Γ, ∑ c ∈ Γ, v818239 (c / c₀) := by
    have := sum_le_sum key
    rwa [sum_const, nsmul_eq_mul] at this
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private theorem w506289 (r : ℕ) (κ K₁ A ε w464709 : ℝ) (k E M D R₀ : ℕ) (hκ : 0 < κ) (hK₁ : 0 < K₁)
    (hA : 0 ≤ A) (w657258 : ε = κ ^ 2 / (384 * K₁)) (w923972 : 0 ≤ w464709)
    (hk : 8 * (r + 16 * A * K₁ / κ + 1) / κ ≤ k)
    (hSU : ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ k' ≤ k,
      ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (s : K) (u : Fin k' → K) (T : ℝ), 0 ≤ T → s ≠ 0 →
      (∀ j, u j ≠ 0 ∧ u j ≠ 1) → (∀ q ∉ S, v121985 q s = 0 ∧ ∀ j, v121985 q (u j) = 0) → v818239 s ≤ T →
      (∀ j, v818239 (u j) ≤ T) → ¬ w536890 E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (v121985 q (u j - 1)) : ℝ) * w370835 q) / finrank ℚ K ≤
          ∑ q ∈ S, w370835 q + A * T + ε * ∑ j, v818239 (u j) + w464709)
    (hM : ∀ (K : Type) [Field K] [NumberField K] (U : Finset K), finrank ℚ K ≤ r →
      (∀ x ∈ U, v818239 x ≤ 8 * (Real.log 2 + 2 * K₁ * (8 * (A + ε * k) * Real.log 2 / κ + w464709)) + 1) → #U ≤ M)
    (hD : ∀ (K : Type) [Field K] [CharZero K] (U : Fin (k + 1) → Finset K) (R : ℕ), 1 ≤ R → (∀ j, R ≤ #(U j)) →
      (#((Fintype.piFinset U).filter fun u => w536890 E u) : ℝ) * R ≤ D * #(Fintype.piFinset U))
    (w488907 : 1 ≤ R₀) (w305649 : 2 * M ≤ R₀) (w814485 : 4 * ((D : ℝ) + k) / κ ≤ R₀)
    (K : Type) [Field K] [NumberField K] (w795580 : finrank ℚ K ≤ r) : ¬ v581810 K κ K₁ R₀ := by
  have hε : 0 < ε := by rw [w657258]; positivity
  have w203211 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ρ₁ : ℝ := 8 * (A + ε * k) * Real.log 2 / κ + w464709 with w176755
  have w784983 : 0 ≤ ρ₁ := by positivity
  set H₀ : ℝ := Real.log 2 + 2 * K₁ * ρ₁ with w093776
  have w004413 : 0 ≤ H₀ := by positivity
  clear_value ρ₁ H₀
  rintro ⟨cls, wt, S, Δ, m, w713276, w169137, w886841, w394419, w619423, hS⟩
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
  have hdr : (finrank ℚ K : ℝ) ≤ r := by exact_mod_cast w795580
  have w587115 : ∀ q : HeightOneSpectrum (𝓞 K), 0 ≤ w370835 q := fun q => Real.log_natCast_nonneg _
  set ρ : ℝ := (∑ q ∈ S, (Δ q : ℝ) * w370835 q) / finrank ℚ K with w287924
  have w401770 : 0 ≤ ρ := div_nonneg (sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (w587115 q)) hd.le
  set H₁ : ℝ := Real.log 2 + 2 * K₁ * ρ with w087344
  have hH₁ : 0 < H₁ := by positivity
  set T : ℝ := 8 * H₁ / κ with w921673
  have hT : 0 < T := by positivity
  clear_value ρ H₁ T
  set B : ℝ := r * ρ + A * T + ε * k * T + w464709 with w575850
  have hB : 0 ≤ B := by positivity
  clear_value B
  have w687160 : ∑ q ∈ S, w370835 q ≤ r * ρ := by
    have h1 : ∑ q ∈ S, w370835 q ≤ ∑ q ∈ S, (Δ q : ℝ) * w370835 q :=
      sum_le_sum fun q hq => le_mul_of_one_le_left (w587115 q) (by exact_mod_cast (hS q hq).1)
    have h2 : ∑ q ∈ S, (Δ q : ℝ) * w370835 q = finrank ℚ K * ρ := by
      rw [w287924]; field_simp
    nlinarith
  have w459090 : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, v121985 q s = 0 ∧ ∀ j, v121985 q (u j) = 0) → v818239 s ≤ T → (∀ j, v818239 (u j) ≤ T) →
      ¬ w536890 E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (v121985 q (u j - 1)) : ℝ) * w370835 q) / finrank ℚ K ≤ B := by
    intro k' hk' s u hs hu w240064 w941848 w070823 w647923
    have h := hSU K w795580 k' hk' S s u T hT.le hs hu w240064 w941848 w070823 w647923
    have hsum : ∑ j, v818239 (u j) ≤ k * T := by
      have h3 := sum_le_card_nsmul univ (fun j => v818239 (u j)) T fun j _ => w070823 j
      simp only [card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      have h4 : (k' : ℝ) * T ≤ k * T := mul_le_mul_of_nonneg_right (by exact_mod_cast hk') hT.le
      linarith
    have w335074 : ε * ∑ j, v818239 (u j) ≤ ε * k * T := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum hε.le
    linarith
  set B' : ℝ := B + k * ρ / 3 * ((D + k) / R₀) with w459324
  set β : ℝ := 2 * k * ρ / (3 * T) with w181592
  have hB' : 0 ≤ B' := by positivity
  have hβ : 0 ≤ β := by positivity
  clear_value B' β
  have w205491 : ∀ Γ ∈ cls.filter fun Γ => R₀ ≤ #Γ,
      (k : ℝ) * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, w022087 S Δ (c / c₀)) / (#Γ : ℝ) ^ 2) ≤
        B' + β * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, v818239 (c / c₀)) / (#Γ : ℝ) ^ 2) := by
    intro Γ hΓ
    obtain ⟨w107990, w520645⟩ := mem_filter.1 hΓ
    obtain ⟨w880138, h0⟩ := w713276 Γ w107990
    have hn : (0 : ℝ) < #Γ := by exact_mod_cast w880138.card_pos
    have hc : ∀ c₀ ∈ Γ, (k : ℝ) * ((∑ c ∈ Γ, w022087 S Δ (c / c₀)) / #Γ) ≤
        B' + β * ((∑ c ∈ Γ, v818239 (c / c₀)) / #Γ) := fun c₀ hc₀ => by
      rw [w459324, w181592]
      exact w312312 S Δ Γ c₀ k E D R₀ ρ T B h0 hc₀
        (fun c hc q hq => (w394419 Γ w107990 c hc c₀ hc₀).1 q hq) w520645 w488907 w287924 hT hB
        (fun U R hR hU => hD K U R hR hU) w459090
    have e1 : (k : ℝ) * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, w022087 S Δ (c / c₀)) / (#Γ : ℝ) ^ 2) =
        (∑ c₀ ∈ Γ, (k : ℝ) * ((∑ c ∈ Γ, w022087 S Δ (c / c₀)) / #Γ)) / #Γ := by
      rw [← mul_sum, ← sum_div]; field_simp
    have e2 : B' + β * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, v818239 (c / c₀)) / (#Γ : ℝ) ^ 2) =
        (∑ c₀ ∈ Γ, (B' + β * ((∑ c ∈ Γ, v818239 (c / c₀)) / #Γ))) / #Γ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_div]; field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (sum_le_sum hc) hn.le
  have w279374 := w979789 cls wt S Δ κ R₀ w713276 fun q hq => (hS q hq).2.2
  have w238452 := w283039 cls wt S Δ m K₁ R₀ w713276 w169137 w886841 w394419 fun q hq => (hS q hq).2.1
  rw [← w287924] at w279374 w238452
  rw [← w087344] at w238452
  have w144036 : ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ ≤ 1 :=
    w886841 ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Γ _ _ => w169137 Γ
  have w895817 : (k : ℝ) * (κ * ρ / 3) ≤ B' + β * H₁ := by
    calc (k : ℝ) * (κ * ρ / 3)
        ≤ k * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, w022087 S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left w279374 (Nat.cast_nonneg _)
      _ = ∑ Γ ∈ cls with R₀ ≤ #Γ,
            wt Γ * ((k : ℝ) * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, w022087 S Δ (c / c₀)) / (#Γ : ℝ) ^ 2)) := by
          rw [mul_sum]; exact sum_congr rfl fun Γ _ => by ring
      _ ≤ ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (B' + β * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, v818239 (c / c₀)) / (#Γ : ℝ) ^ 2)) :=
          sum_le_sum fun Γ hΓ => mul_le_mul_of_nonneg_left (w205491 Γ hΓ) (w169137 Γ)
      _ = B' * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ +
            β * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, v818239 (c / c₀)) / (#Γ : ℝ) ^ 2 := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun Γ _ => by ring
      _ ≤ B' * 1 + β * H₁ :=
          add_le_add (mul_le_mul_of_nonneg_left w144036 hB') (mul_le_mul_of_nonneg_left w238452 hβ)
      _ = B' + β * H₁ := by ring
  have w893207 : β * H₁ = k * κ * ρ / 12 := by
    rw [w181592, w921673]; field_simp; ring
  have w732115 : k * ρ / 3 * (((D : ℝ) + k) / R₀) ≤ k * κ * ρ / 12 := by
    have hR : (0 : ℝ) < R₀ := by exact_mod_cast w488907
    have h1 : ((D : ℝ) + k) / R₀ ≤ κ / 4 := by
      rw [div_le_iff₀ hR]
      rw [div_le_iff₀ hκ] at w814485
      linarith
    calc k * ρ / 3 * (((D : ℝ) + k) / R₀) ≤ k * ρ / 3 * (κ / 4) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k * κ * ρ / 12 := by ring
  have w613175 : ε * k * T = 8 * ε * k * Real.log 2 / κ + k * κ * ρ / 24 := by
    rw [w657258, w921673, w087344]; field_simp; ring
  have w074880 : A * T = 8 * A * Real.log 2 / κ + 16 * A * K₁ / κ * ρ := by
    rw [w921673, w087344]; field_simp; ring
  have hk' : (r : ℝ) + 16 * A * K₁ / κ + 1 ≤ k * κ / 8 := by
    rw [div_le_iff₀ hκ] at hk
    linarith
  have w794749 : ρ ≤ ρ₁ := by
    have h1 : (k : ℝ) * κ * ρ / 6 ≤ B := by
      have := w895817
      rw [w459324, w893207] at this
      linarith [w732115]
    rw [w575850, w613175, w074880] at h1
    have h2 := mul_le_mul_of_nonneg_right hk' w401770
    rw [w176755]
    have h3 : 8 * ε * k * Real.log 2 / κ + 8 * A * Real.log 2 / κ = 8 * (A + ε * k) * Real.log 2 / κ := by ring
    linarith
  have w974735 : ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, v818239 (c / c₀)) / (#Γ : ℝ) ^ 2 ≤ H₀ := by
    refine w238452.trans ?_
    rw [w093776]
    have := mul_le_mul_of_nonneg_left w794749 (by positivity : (0 : ℝ) ≤ 2 * K₁)
    linarith
  have w800715 : (8 * H₀ + 1) / 2 * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ ≤
      ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, v818239 (c / c₀)) / (#Γ : ℝ) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun Γ hΓ => ?_
    obtain ⟨w107990, w520645⟩ := mem_filter.1 hΓ
    obtain ⟨w880138, h0⟩ := w713276 Γ w107990
    have h := w850898 Γ (8 * H₀ + 1) M (by positivity) h0 w880138
      (fun U hU => hM K U w795580 hU) (w305649.trans w520645)
    rw [mul_div_assoc]
    calc (8 * H₀ + 1) / 2 * wt Γ = wt Γ * ((8 * H₀ + 1) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (w169137 Γ)
  have w376869 : (8 * H₀ + 1) / 2 * (1 / 4) ≤ (8 * H₀ + 1) / 2 * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ :=
    mul_le_mul_of_nonneg_left w619423 (by positivity)
  linarith

theorem w851440 : w711341 := by
  intro hN w374813 G hU u g hu hg w839725 K _ _ w795580
  obtain ⟨E, hE⟩ : ∃ E, E = G g := ⟨_, rfl⟩
  rw [← hE] at w839725 ⊢
  obtain ⟨k, hk⟩ : ∃ k, k = 656 * u ^ 5 := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, R₀ = 2 ^ (E + 2) ^ g := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (E + 2) ^ (k + 3) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ P := ⟨_, rfl⟩
  rw [← hR₀]
  have w150750 : u ≤ u ^ 5 := Nat.le_self_pow (by norm_num) u
  have w572464 : u ^ 3 ≤ u ^ 5 := Nat.pow_le_pow_right hu (by norm_num)
  have w806489 : 1 ≤ u ^ 5 := Nat.one_le_pow _ _ hu
  have w105152 : k + 4 ≤ g := by omega
  have w149313 : 2000 ≤ E := by omega
  have w126389 : 2 * 2 ^ (10 * (u + 1) ^ 3 * (E ^ 2 + 1)) ≤ R₀ := by
    rw [hR₀, ← pow_succ']
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have h1 : (u + 1) ^ 3 ≤ E := by
      have : (u + 1) ^ 3 ≤ (2 * u) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have w376869 : (2 * u) ^ 3 = 8 * u ^ 3 := by ring
      omega
    have h2 : 10 * E * (E ^ 2 + 1) + 1 ≤ (E + 2) ^ 4 := by nlinarith [Nat.mul_le_mul_right (E ^ 3) w149313]
    have h3 : (E + 2) ^ 4 ≤ (E + 2) ^ g := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 10 * (u + 1) ^ 3 * (E ^ 2 + 1) ≤ 10 * E * (E ^ 2 + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 h1)
    omega
  have w054985 : 4 * (D + k) * u ≤ R₀ := by
    have w203611 : E + 2 ≤ P := hP ▸ Nat.le_self_pow (by omega) _
    have w883164 : P < D := hD ▸ Nat.lt_two_pow_self
    have w322482 : 2 * P ≤ (E + 2) ^ g := by
      calc 2 * P ≤ (E + 2) * P := Nat.mul_le_mul_right _ (by omega)
        _ = (E + 2) ^ (k + 4) := by rw [hP]; ring
        _ ≤ (E + 2) ^ g := Nat.pow_le_pow_right (by omega) w105152
    have w065424 : D * D ≤ R₀ := by
      rw [hD, hR₀, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have w352744 : k ≤ D := by omega
    have w854842 : 8 * u ≤ D := by omega
    nlinarith [Nat.mul_le_mul_right u w352744, Nat.mul_le_mul_left D w854842]
  have hx : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hx0 : (0 : ℝ) < u := by linarith
  have hx2 : (u : ℝ) ^ 2 ≤ (u : ℝ) ^ 5 := pow_le_pow_right₀ hx (by norm_num)
  have hx3 : (u : ℝ) ^ 3 ≤ (u : ℝ) ^ 5 := pow_le_pow_right₀ hx (by norm_num)
  have hx1 : (u : ℝ) ≤ (u : ℝ) ^ 5 := by simpa using pow_le_pow_right₀ hx (by norm_num : 1 ≤ 5)
  have w942730 : (k : ℝ) = 656 * (u : ℝ) ^ 5 := by rw [hk]; push_cast; ring
  have w939040 : (g : ℝ) = 2000 * (u : ℝ) ^ 5 := by rw [hg]; push_cast; ring
  have w120792 : 2000 * (u : ℝ) ^ 5 ≤ E := by rw [← w939040]; exact_mod_cast w839725
  have w157548 : ∀ a : ℝ, a / (1 / (u : ℝ)) = a * u := fun a => by rw [div_div_eq_mul_div, div_one]
  have w831488 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have w262360 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine w506289 u (1 / u) u (4 * (u : ℝ) ^ 2 + 1) (1 / (384 * (u : ℝ) ^ 3)) (2 * (u : ℝ) ^ 2 + 2 * k + E)
    k E (2 ^ (10 * (u + 1) ^ 3 * (E ^ 2 + 1))) D R₀ (by positivity) hx0 (by positivity)
    (by field_simp) (by positivity) ?_ ?_ ?_ ?_ (hR₀ ▸ Nat.one_le_two_pow) w126389 ?_ K w795580
  · rw [w157548, w157548, w942730]
    nlinarith
  · intro K' _ _ w237745 k' hk' S s v T hT hs w573381 w970961 w941848 w674706 w647923
    have h3 : 3 ≤ 1 / (384 * (u : ℝ) ^ 3) * g := by
      rw [w939040, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      nlinarith
    have h := hU u k' g _ (by omega) (by omega) h3 K' w237745 S s v T hT hs w573381 w970961 w941848 w674706 (hE ▸ w647923)
    have w655933 : (k' : ℝ) ≤ k := by exact_mod_cast hk'
    rw [← hE] at h
    linarith
  · intro K' _ _ U w237745 w623420
    refine hN u (E ^ 2) K' U w237745 fun y hy => (w623420 y hy).trans ?_
    have w951981 : 1 / (384 * (u : ℝ) ^ 3) * k = 41 / 24 * (u : ℝ) ^ 2 := by rw [w942730]; field_simp; ring
    rw [w951981, w157548, w942730]
    have hA : 0 ≤ 8 * (4 * (u : ℝ) ^ 2 + 1 + 41 / 24 * (u : ℝ) ^ 2) * (u : ℝ) := by positivity
    have w569935 := mul_le_mul_of_nonneg_left w831488 hA
    have hρ : 8 * (4 * (u : ℝ) ^ 2 + 1 + 41 / 24 * (u : ℝ) ^ 2) * Real.log 2 * u +
        (2 * (u : ℝ) ^ 2 + 2 * (656 * (u : ℝ) ^ 5) + E) ≤ 2 * E := by nlinarith
    have w076856 : (2000 : ℝ) ≤ E := by nlinarith
    push_cast
    nlinarith
  · intro K' _ _ U R hR w417225
    have h := w374813 E (k + 1) K' U R hR w417225
    rwa [show k + 1 + 2 = k + 3 by ring, ← hP, ← hD] at h
  · rw [w157548]
    exact_mod_cast w054985

end w387988.w898504.w363232
