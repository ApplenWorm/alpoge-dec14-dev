import P.M55303

noncomputable section

namespace w439130.w285463.v296206
open v861911

namespace v383891
open NumberField Module Height

theorem w605711 {E : Type} [Field E] [NumberField E] (g : E) :
    ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (v g)⁻¹) ≤ logHeight₁ g := by
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq]
  refine le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
    (finsum_nonneg fun _ => Real.posLog_nonneg)
  rw [map_inv₀, Real.posLog_eq_log_max_one (x := (v g)⁻¹) (inv_nonneg.2 (v.1.nonneg g))]

theorem w142233 {ι : Type} (Z : Finset ι) (x : ι → ℝ) (c δ : ℝ) (hc : 1 ≤ c) :
    Real.log (2 * (c * ∏ z ∈ Z, (max 1 (x z)⁻¹) ^ δ)) =
      Real.log 2 + Real.log c + δ * ∑ z ∈ Z, Real.log (max 1 (x z)⁻¹) := by
  have hp : ∀ z ∈ Z, (max 1 (x z)⁻¹) ^ δ ≠ 0 := fun z _ =>
    (Real.rpow_pos_of_pos (lt_max_of_lt_left one_pos) δ).ne'
  rw [Real.log_mul two_ne_zero (mul_ne_zero (by linarith) (Finset.prod_ne_zero_iff.2 hp)),
    Real.log_mul (by linarith) (Finset.prod_ne_zero_iff.2 hp), Real.log_prod hp, Finset.mul_sum]
  simp only [Real.log_rpow (lt_max_of_lt_left one_pos)]
  ring

theorem w193802 {F K : Type} [Field F] [Field K] [Algebra F K] (m : ℕ) (a : K)
    (ω : Ω[K⁄F]) : v440608 F m (a • ω) = a ^ m • v440608 F m ω := by
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin m => Ω[K⁄F])).map_smul_univ
    (fun _ => a) (fun _ => ω)
  simpa [Finset.prod_const, v440608] using h

theorem w494266 {F K : Type} [Field F] [Field K] [Algebra F K] (m : ℕ) :
    v440608 F (m + 1) (0 : Ω[K⁄F]) = 0 :=
  (PiTensorProduct.tprod K (s := fun _ : Fin (m + 1) => Ω[K⁄F])).map_coord_zero 0 rfl

theorem w563317 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (v : AbsoluteValue F ℝ) (m M N : ℕ)
    (τ s : K) (H : ℝ) (hW : ∀ W : ValuationSubring K, (∀ a, algebraMap F K a ∈ W ↔ v a ≤ 1) →
      ∃ z : K × K × F, w147810 τ M H z ∧ w748591 {x | (N : K) * x ∈ W} m s z) :
    w931088 (((N : K) * s) • v440608 F m (KaehlerDifferential.D F K τ)) v := by
  intro W w573381
  obtain ⟨⟨u, d, g⟩, ⟨hD, hd, -⟩, hf⟩ := hW W w573381
  simp only at hD hd
  refine ⟨(N : K) * (s * (u / d) ^ m), hf.elim (·.2.1) (·.2.1), u, ?_⟩
  by_cases hu : u = 0
  · subst hu
    have h0 : KaehlerDifferential.D F K τ = 0 := by
      rw [map_zero, eq_comm, smul_eq_zero] at hD
      exact hD.resolve_left hd
    rcases m with _ | m
    · simp [h0]
    · simp [h0, w494266]
  · rw [hD, smul_smul, w193802, smul_smul, mul_assoc (N : K), mul_assoc s,
      ← mul_pow, show u / d * (u⁻¹ * d) = 1 by field_simp, one_pow, mul_one]

theorem v044035 : w554695 := by
  intro G mass w630835 m k M N hm
  have gauge := G.w848558
  have compare := G.w750394
  have param := G.w233613
  have scale := G.w405439
  have hδ : (0 : ℝ) < 1 := one_pos
  obtain ⟨δ', w975505⟩ : ∃ δ' : ℝ, δ' = 1 / (k * m * M + 1) := ⟨_, rfl⟩
  have w815056 : (0 : ℝ) ≤ k * m * M := by positivity
  have w472162 : 0 < δ' := w975505 ▸ div_pos hδ (by linarith)
  have w383500 : (k * m * M : ℝ) * δ' ≤ 1 := by
    rw [w975505, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨c₀, hc₀, w749115⟩ := mass m M N δ' hm w472162
  refine ⟨k * m * (Real.log 2 + Real.log c₀) + (k + 2) * Real.log ((N : ℕ) : ℝ), ?_⟩
  intro E _ _ C x T n n' a b H h ha hb w521530 hcan
  obtain ⟨τ, l, Y, Z, R, hτ, hl, hY, w502759, w512847, hZc, hR, w051453, w604799⟩ := w521530
  have hH : 0 ≤ H := (Finset.sum_nonneg fun x _ => zero_le_logHeight₁ x).trans w051453
  have w653367 : w199692 E C.field := (G.words' E C).1
  have w592256 : Transcendental E τ := (param E C x τ hτ).1
  choose y w315501 w931535 w295416 using fun v : InfinitePlace E =>
    w604799 (fun N' => {e : E | ‖v.embedding e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge E).2.1 v.embedding)
  choose y' w347165 w270672 w491924 using fun v : FinitePlace E =>
    w604799 (fun N' => {e : E | v (((N' : ℕ) : E) * e) ≤ 1}) ((gauge E).2.2 v)
  choose ρ hρ w931535 using w931535
  choose ρ' w694965 w270672 using w270672
  obtain ⟨A, hA⟩ : ∃ A : InfinitePlace E → ℝ, ∀ v, A v = c₀ * ∏ z ∈ Z, (max 1 (v z.2.2)⁻¹) ^ δ' :=
    ⟨_, fun _ => rfl⟩
  have hA1 : ∀ v, 1 ≤ A v := fun v => by
    rw [hA]
    exact one_le_mul_of_one_le_of_one_le hc₀
      (Finset.one_le_prod₀ fun z _ => Real.one_le_rpow (le_max_left _ _) w472162.le)
  have hfin : (Set.range fun v : FinitePlace E => (y' v).2).Finite :=
    (hY.image Prod.snd).subset (Set.range_subset_iff.2 fun v => ⟨y' v, w347165 v, rfl⟩)
  have w935164 : ∀ v : InfinitePlace E, ∀ σ, InfinitePlace.mk σ = v →
      w588337 σ m (y v).1 τ ≤ ENNReal.ofReal (A v) := by
    intro v σ hσ
    have key := w749115 E C.field w653367 σ τ (y v).1 H Z w592256 w512847 hZc fun χ =>
      w295416 v (fun N' => {e | ‖χ.1 e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge C.field).2.1 χ.1) fun M' e he => by
        have w681963 : ‖v.embedding e‖ ≤ ((M' : ℕ) : ℝ) := he
        show ‖χ.1 (algebraMap E C.field e)‖ ≤ ((M' : ℕ) : ℝ)
        rw [← RingHom.comp_apply, χ.2, ← InfinitePlace.apply, hσ, ← InfinitePlace.norm_embedding_eq]
        exact w681963
    subst hσ
    rw [hA]
    simpa only [InfinitePlace.apply] using key
  have w890153 := scale E C x T m N h τ (fun v => (y v).1) (fun v => (y v).2) (fun v => (y' v).1)
    (fun v => (y' v).2) A hm N.pos hcan hτ hfin (fun v => ⟨w502759 _ (w315501 v), hA1 v, w935164 v⟩)
    fun v => ⟨w502759 _ (w347165 v), w563317 v.1 m M N τ (y' v).1 H fun W hW => by
      obtain ⟨z, hz, hfz⟩ := w491924 v (fun M' => {e | ((M' : ℕ) : C.field) * e ∈ W})
        ((gauge C.field).1 W) fun M' e he => by
          have := (hW (((M' : ℕ) : E) * e)).2 he
          show ((M' : ℕ) : C.field) * algebraMap E C.field e ∈ W
          simpa only [map_mul, map_natCast] using this
      exact ⟨z, hZc z hz, hfz⟩⟩
  have hcmp := compare E n n' m k N a b l (fun v => (y v).2 / ρ v) (fun v => (y' v).2 / ρ' v) hm N.pos ha hb hl
    ((hfin.image2 (· / ·) R.finite_toSet).subset (Set.range_subset_iff.2 fun v => ⟨_, ⟨v, rfl⟩, _, w694965 v, rfl⟩))
    (fun v => ⟨div_ne_zero (w502759 _ (w315501 v)).2.2 (ne_of_mem_of_not_mem (hρ v) hR), by
      obtain ⟨j, hj⟩ := w931535 v
      exact ⟨j, fun i => by
        obtain ⟨g, hg, e⟩ := hj i
        exact ⟨g, by rw [← InfinitePlace.norm_embedding_eq]; exact hg, e⟩⟩⟩)
    fun v => ⟨div_ne_zero (w502759 _ (w347165 v)).2.2 (ne_of_mem_of_not_mem (w694965 v) hR), w270672 v⟩
  have s0 := mul_le_mul_of_nonneg_left ((w630835 E R _ ρ _ ρ' hR (fun v => ⟨(w502759 _ (w315501 v)).2.2, hρ v⟩)
    (fun v => ⟨(w502759 _ (w347165 v)).2.2, w694965 v⟩) hfin).trans (add_le_add le_rfl w051453)) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have hT : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (2 * A v) ≤
      finrank ℚ E * (Real.log 2 + Real.log c₀) + δ' * (M * H) := by
    have e1 : ∀ v : InfinitePlace E, (v.mult : ℝ) * Real.log (2 * A v) = v.mult *
        (Real.log 2 + Real.log c₀) + δ' * ∑ z ∈ Z, v.mult * Real.log (max 1 (v z.2.2)⁻¹) := by
      intro v
      rw [hA, w142233 Z (fun z => v z.2.2) c₀ δ' hc₀, Finset.mul_sum, Finset.mul_sum]
      simp only [mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have w387345 : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_add_distrib, ← Finset.sum_mul, w387345,
      ← Finset.mul_sum, Finset.sum_comm]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ w472162.le)
    calc ∑ z ∈ Z, ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (v z.2.2)⁻¹)
        ≤ ∑ _z ∈ Z, H := Finset.sum_le_sum fun z hz => (w605711 z.2.2).trans (hZc z hz).2.2.2.2
      _ = Z.card * H := by simp
      _ ≤ M * H := by gcongr
  have s1 := mul_le_mul_of_nonneg_left w890153 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have s2 := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ k * m)
  have w624511 := mul_le_mul_of_nonneg_right w383500 hH
  linarith

end v383891

theorem w012270 : w554695 := v383891.v044035

end w439130.w285463.v296206
