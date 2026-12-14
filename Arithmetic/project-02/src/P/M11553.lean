import P.M83199

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace w439130.w705092.w151119.w326271
open w541206

section Map

variable {R S : Type} [CommRing R] [CommRing S]

private def v878620 (φ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun f := f.map φ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (f := (φ : R →ₙ+* S))
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

private lemma w199332 (φ : R →+* S) (f : R⸨X⸩) (n : ℤ) : (v878620 φ f).coeff n = φ (f.coeff n) := rfl

private lemma w236641 (φ : R →+* S) (r : R) : v878620 φ (HahnSeries.C r) = HahnSeries.C (φ r) :=
  HahnSeries.map_C r φ

private lemma v544131 (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = (n + 1) • f.coeff (n + 1) := by
  have := LaurentSeries.derivative_iterate_coeff (R := R) 1 f n
  simp only [Function.iterate_one] at this
  rw [this]
  simp

private lemma v570845 (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.C r := by
  rw [HahnSeries.algebraMap_apply']
  simp

private lemma w878017 (φ : R →+* S) (f : R⸨X⸩) :
    v878620 φ (LaurentSeries.derivative R f) = LaurentSeries.derivative S (v878620 φ f) := by
  ext n
  simp only [w199332, v544131, map_zsmul]

private lemma w685284 {σ : Type} (φ : R →+* S) (Y : σ → R⸨X⸩) (P : MvPolynomial σ R) :
    v878620 φ (aeval Y P) = aeval (fun i => v878620 φ (Y i)) (map φ P) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  ext r : 1
  simp only [RingHom.comp_apply, v570845, w236641]

private lemma w509166 {K L : Type} [Field K] [Field L] (φ : K →+* L) : Function.Injective (v878620 φ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext n
  have := congrArg (fun g : L⸨X⸩ => g.coeff n) hf
  simpa [w199332] using this

private lemma w521468 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u w : Fin 3 → A) :
    crossProduct (fun i => f (u i)) (fun i => f (w i)) = fun i => f (crossProduct u w i) := by
  ext i; fin_cases i <;> simp [cross_apply]

end Map

theorem w541559 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : w900539 δ Δ)
    (gb : w803156) (inf : w643926) {E : Type} [Field E] [NumberField E] (v : InfinitePlace E)
    (G : w042895 E) (hG : G.IsHomogeneous δ) (hs : w209013 G) (a : E) (ha0 : a ≠ 0)
    (ha : ∀ m, v (a * G.coeff m) ≤ 1) (x : Fin 3 → E) (hx : x ≠ 0) (X' : Fin 3 → E⸨X⸩) (ρ' c y z : E⸨X⸩)
    (n : ℕ) (H H' : w042895 E) (hb : w863326 G x X' ρ') (hy1 : w371391 (2 * w236986 δ) y)
    (w922698 : w371391 (2 * w236986 δ + 1) z) (hy : v804745 {t | v t ≤ 1} y) (hz : v804745 {t | v t ≤ 1} z)
    (hc : c ≠ 0) (w562137 : ∀ j, c * X' j ∈ Algebra.adjoin E {y, z}) (hH : H.IsHomogeneous n)
    (w837062 : H'.IsHomogeneous n) (w713276 : aeval X' H' ≠ 0) (heq : y * aeval X' H' = z * aeval X' H) :
    v (v080867 Δ (C a * G)) ≤ 2 ^ (3 * δ) ^ 5 ∧
      ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a) ^ 2 * v (v080867 Δ (C a * G)) ≤
        (10 ^ 4 * δ) ^ 2 * 2 ^ (3 * δ) ^ 7 := by
  set φ : E →+* ℂ := v.embedding
  have w573381 : ∀ t, v t = ‖φ t‖ := fun t => (InfinitePlace.norm_embedding_eq v t).symm
  set Φ := v878620 φ with hΦ
  have w731878 : ∀ r, Φ (HahnSeries.C r) = HahnSeries.C (φ r) := w236641 φ
  have w602450 : ∀ (f : E⸨X⸩) k, (Φ f).coeff k = φ (f.coeff k) := w199332 φ
  have w064575 : ∀ (Y : Fin 3 → E⸨X⸩) (P : w042895 E), Φ (aeval Y P) = aeval (fun i => Φ (Y i)) (map φ P) :=
    w685284 φ
  have w469143 : ∀ f, Φ (LaurentSeries.derivative E f) = LaurentSeries.derivative ℂ (Φ f) := w878017 φ
  have w334834 : Function.Injective Φ := w509166 φ
  set Gc : w042895 ℂ := map φ (C a * G)
  have w568790 : Gc.IsHomogeneous δ := by
    exact (hG.C_mul a).map φ
  have w639332 : ∀ m, ‖Gc.coeff m‖ ≤ 1 := by
    intro m
    simp only [Gc, coeff_map, coeff_C_mul]
    rw [← w573381]; exact ha m
  have w107972 : v080867 Δ Gc = φ (v080867 Δ (C a * G)) := by
    unfold v080867
    simp only [Gc, coeff_map]
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  have w826729 : v (v080867 Δ (C a * G)) = ‖v080867 Δ Gc‖ := by rw [w107972, w573381]
  refine ⟨?_, ?_⟩
  · rw [w826729]; exact (gb δ Δ hδ hΔ Gc 0 w568790 w639332).1
  have hφa : φ a ≠ 0 := (map_ne_zero φ).2 ha0
  have w890153 : w209013 Gc := by
    intro L _ ρ w h0 hpd
    have w538380 : (ρ.comp φ) a ≠ 0 := by simpa using (map_ne_zero ρ).2 hφa
    apply hs L (ρ.comp φ) w
    · simp only [Gc, eval₂_map, eval₂_mul, eval₂_C] at h0
      exact (mul_eq_zero.mp h0).resolve_left w538380
    · intro i
      have := hpd i
      simp only [Gc, pderiv_map, pderiv_C_mul, eval₂_map, eval₂_mul, eval₂_C] at this
      exact (mul_eq_zero.mp this).resolve_left w538380
  set w673928 : Fin 3 → ℂ⸨X⸩ := fun i => Φ (X' i) with w327966
  set w755656 : ℂ⸨X⸩ := HahnSeries.C (φ a)⁻¹ * Φ ρ' with w770969
  have w564680 : ∀ i, w466165 Gc w673928 i = HahnSeries.C (φ a) * Φ (w466165 G X' i) := by
    intro i
    have : w466165 Gc w673928 i = Φ (aeval X' (pderiv i (C a * G))) := by
      simp only [w466165, Gc, pderiv_map, w673928]; rw [w064575]
    rw [this, pderiv_C_mul]
    simp only [map_mul, aeval_C, v570845, w731878]
    rfl
  have hbc : w863326 Gc (φ ∘ x) w673928 w755656 := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hb
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Gc, w673928]
      rw [← w064575, map_mul, aeval_C, h1, mul_zero, map_zero]
    · intro i
      refine ⟨?_, fun n hn => ?_⟩
      · simp [w673928, w602450, (h2 i).1]
      · simp [w673928, w602450, (h2 i).2 n hn]
    · intro n hn
      simp [w755656, HahnSeries.C_mul_eq_smul, w602450, h3 n hn]
    · simp only [w755656, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero (inv_ne_zero hφa) ((map_ne_zero φ).2 h4.ne_zero))
    · have hd : (fun i => LaurentSeries.derivative ℂ (w673928 i)) =
          fun i => Φ (LaurentSeries.derivative E (X' i)) := by
        funext i; simp only [w673928]; rw [w469143]
      rw [hd, w327966, w521468]
      funext i
      have := congrFun h5 i
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [this, w564680, map_mul]
      have hC : HahnSeries.C (φ a)⁻¹ * HahnSeries.C (φ a) = (1 : ℂ⸨X⸩) := by
        rw [← map_mul, inv_mul_cancel₀ hφa, map_one]
      linear_combination (-(Φ ρ' * Φ (w466165 G X' i))) * hC
  have hxc : (φ ∘ x) ≠ 0 := by
    intro h; apply hx; funext i
    have := congrFun h i
    simpa using this
  have hyc : w371391 (2 * w236986 δ) (Φ y) :=
    ⟨by rw [w602450, hy1.1, map_one], fun n hn => by rw [w602450, hy1.2 n hn, map_zero]⟩
  have w100591 : w371391 (2 * w236986 δ + 1) (Φ z) :=
    ⟨by rw [w602450, w922698.1, map_one], fun n hn => by rw [w602450, w922698.2 n hn, map_zero]⟩
  have w072924 : v804745 {w : ℂ | ‖w‖ ≤ 1} (Φ y) := fun k => by
    show ‖(Φ y).coeff k‖ ≤ 1
    rw [w602450, ← w573381]; exact hy k
  have w925840 : v804745 {w : ℂ | ‖w‖ ≤ 1} (Φ z) := fun k => by
    show ‖(Φ z).coeff k‖ ≤ 1
    rw [w602450, ← w573381]; exact hz k
  have hcc : Φ c ≠ 0 := fun h => hc (w334834 (by rw [h, map_zero]))
  have hadj : ∀ f ∈ Algebra.adjoin E ({y, z} : Set E⸨X⸩),
      Φ f ∈ Algebra.adjoin ℂ ({Φ y, Φ z} : Set ℂ⸨X⸩) := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with rfl | rfl
      · exact Algebra.subset_adjoin (by simp)
      · exact Algebra.subset_adjoin (by simp)
    | algebraMap e =>
      rw [v570845, w236641, ← v570845]
      exact Subalgebra.algebraMap_mem _ _
    | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
    | mul f g _ _ hf hg => rw [map_mul]; exact mul_mem hf hg
  have w995956 : ∀ j, Φ c * w673928 j ∈ Algebra.adjoin ℂ ({Φ y, Φ z} : Set ℂ⸨X⸩) := fun j => by
    simp only [w673928]; rw [← map_mul]; exact hadj _ (w562137 j)
  have w019694 : aeval w673928 (map φ H') ≠ 0 := by
    simp only [w673928]; rw [← w064575]
    intro h; exact w713276 (w334834 (by rw [h, map_zero]))
  have w774998 : Φ y * aeval w673928 (map φ H') = Φ z * aeval w673928 (map φ H) := by
    simp only [w673928]; rw [← w064575, ← w064575, ← map_mul, ← map_mul, heq]
  have w858042 : (0 : ℝ) < 2 ^ (3 * δ) ^ 7 := by positivity
  set m := Real.sqrt (‖v080867 Δ Gc‖ / 2 ^ (3 * δ) ^ 7)
  have hm : ∀ w : Fin 3 → ℂ, ‖w‖ = 1 → eval w Gc = 0 → m ≤ ‖w466165 Gc w‖ := by
    intro w hw h0
    have := (gb δ Δ hδ hΔ Gc w w568790 w639332).2 hw h0
    calc m ≤ Real.sqrt (‖w466165 Gc w‖ ^ 2) :=
          Real.sqrt_le_sqrt ((div_le_iff₀ w858042).2 (by rw [mul_comm]; exact this))
      _ = ‖w466165 Gc w‖ := Real.sqrt_sq (norm_nonneg _)
  have key := inf δ (2 * w236986 δ) n Gc (map φ H) (map φ H') (φ ∘ x) w673928 w755656 (Φ c) (Φ y) (Φ z) m hδ w568790 w890153 hxc
    hbc hyc w100591 w072924 w925840 hcc w995956 (hH.map φ) (w837062.map φ) w019694 w774998 hm
  have hS : 0 ≤ ⨆ i, v (x i) := Real.iSup_nonneg fun i => by rw [w573381]; exact norm_nonneg _
  have hnx : ‖φ ∘ x‖ = ⨆ i, v (x i) := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg hS).2 fun i => ?_
      rw [Function.comp_apply, ← w573381]
      exact le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) i
    · refine ciSup_le fun i => ?_
      rw [w573381]; exact norm_le_pi_norm (φ ∘ x) i
  have w401770 : ‖w755656.coeff 0‖ = v (ρ'.coeff 0) / v a := by
    simp only [w755656, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, w602450, norm_mul,
      norm_inv, w573381]
    ring
  rw [hnx, w401770] at key
  rw [w826729]
  have hA : 0 ≤ (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a := by
    have h1 : 0 ≤ v (ρ'.coeff 0) := by rw [w573381]; exact norm_nonneg _
    have h2 : 0 ≤ v a := by rw [w573381]; exact norm_nonneg _
    exact div_nonneg (mul_nonneg (pow_nonneg hS _) h1) h2
  have w036682 : (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a * m ≤ 10 ^ 4 * δ := by
    rw [mul_div_assoc]; exact key
  have hsq := pow_le_pow_left₀ (mul_nonneg hA (Real.sqrt_nonneg _)) w036682 2
  rw [mul_pow, Real.sq_sqrt (div_nonneg (norm_nonneg _) w858042.le)] at hsq
  calc ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a) ^ 2 * ‖v080867 Δ Gc‖
      = ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a) ^ 2 * (‖v080867 Δ Gc‖ / (2 : ℝ) ^ (3 * δ) ^ 7) *
          (2 : ℝ) ^ (3 * δ) ^ 7 := by field_simp
    _ ≤ ((10 : ℝ) ^ 4 * δ) ^ 2 * (2 : ℝ) ^ (3 * δ) ^ 7 := by gcongr

end w439130.w705092.w151119.w326271
