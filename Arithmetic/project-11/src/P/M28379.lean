import P.M45813
import P.M71130
import P.M31944

noncomputable section

namespace w403962.w487073.v801307

open NumberField Module Polynomial
open w403962.w525494 (w137327 w608365 w223511 w915336 w200685 w337652)
open w693281 (w153122 w200268)

variable {F : Type} [Field F] [NumberField F]

def w430494 {d : ℕ} {μ : Type} (θ : 𝓞 F) : (μ × Fin d → ℤ) →+ (μ → 𝓞 F) where
  toFun m i := ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ)
  map_zero' := by funext i; simp
  map_add' m m' := by funext i; simp [add_smul, Finset.sum_add_distrib]

def w489593 {μ : Type} (y : μ → 𝓞 F) (w : ℕ) : AddSubgroup (μ → 𝓞 F) :=
  (AddMonoidHom.mk' (fun p : 𝓞 F × (μ → 𝓞 F) => fun i => p.1 * y i + (w : 𝓞 F) * p.2 i)
    (fun p q => by funext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)).range

omit [NumberField F] in
theorem w792267 {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) :
    w430494 θ m i = ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ) := rfl

omit [NumberField F] in
theorem w512511 {μ : Type} (y : μ → 𝓞 F) (w : ℕ) (z : μ → 𝓞 F) :
    z ∈ w489593 y w ↔
      ∃ t : 𝓞 F, ∃ v : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * v i = z i := by
  simp [w489593, funext_iff]

theorem w032456 {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) {E : ℝ}
    (hE : 0 ≤ E) (hm : ∀ a, |(m (i, a) : ℝ)| ≤ Real.exp E) :
    w439130.v896959.w168457 (w430494 θ m i) ≤ E + d * w439130.v896959.w168457 θ + d := by
  have h := w119883 Finset.univ (fun a : Fin d => m (i, a) • θ ^ (a : ℕ))
    (add_nonneg hE (mul_nonneg d.cast_nonneg (w779849 θ))) fun a _ => by
      have := mul_le_mul_of_nonneg_right (Nat.cast_le.2 a.isLt.le) (w779849 θ)
      linarith [w102211 (m (i, a)) (θ ^ (a : ℕ)), w903329 hE (hm a),
        w200685 θ a]
  rwa [Finset.card_univ, Fintype.card_fin] at h

private theorem w331432 {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : w200268 F d θ f Δ co) (a : ℕ) :
    w439130.v896959.w168457 (w478021 f θ a) ≤
      (d + 1) * w153122 d * w439130.v896959.w627752 F + d := by
  have hθ : w439130.v896959.w168457 θ ≤ w153122 d * w439130.v896959.w627752 F := hT.w231143
  have hK : 0 ≤ (d + 1) * (w153122 d : ℝ) * w439130.v896959.w627752 F :=
    mul_nonneg (by positivity) (by linarith [w421693 (F := F)])
  have h := w119883 (Finset.range (f.natDegree - a)) (fun i => f.coeff (a + 1 + i) • θ ^ i)
    (B := (d + 1) * w153122 d * w439130.v896959.w627752 F) hK fun i hi => by
      rw [Finset.mem_range, hT.natDegree_eq] at hi
      have := mul_le_mul (Nat.cast_le.2 (by omega : i ≤ d)) hθ (w779849 θ) d.cast_nonneg
      have : w439130.v023688 (f.coeff (a + 1 + i)) ≤ w153122 d * w439130.v896959.w627752 F :=
        hT.w622058 (a + 1 + i)
      linarith [w102211 (f.coeff (a + 1 + i)) (θ ^ i), w200685 θ i]
  have : ((f.natDegree - a : ℕ) : ℝ) ≤ d := by rw [hT.natDegree_eq]; exact_mod_cast d.sub_le a
  rw [Finset.card_range] at h
  exact h.trans (by linarith)

theorem w278058 {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : w200268 F d θ f Δ co) {μ : Type} [Fintype μ]
    (y : μ → 𝓞 F) (w B : ℕ) {L Y : ℝ} (hB : 1 ≤ B) (hY : ∀ i, w439130.v896959.w168457 (y i) ≤ Y)
    (hsize : (Fintype.card (μ × Fin d) : ℝ) * B *
        Real.exp (Y + (d + 1) * w153122 d * w439130.v896959.w627752 F) < w)
    (w740289 : Real.log B + (d + 1) * w153122 d * w439130.v896959.w627752 F + 2 * d ≤ L)
    (hrel : ∀ c : μ → 𝓞 F, (∀ i, w439130.v896959.w168457 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) :
    w473657 ((w489593 y w).comap (w430494 (d := d) θ)) w B := by
  classical
  intro l hl w157548
  have hD := w421693 (F := F)
  have hθ : w439130.v896959.w168457 θ ≤ w153122 d * w439130.v896959.w627752 F := hT.w231143
  have w885552 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hK : 0 ≤ (d + 1) * (w153122 d : ℝ) * w439130.v896959.w627752 F :=
    mul_nonneg (by positivity) (by linarith)
  have w734129 : ∀ (j : Fin d) (p : μ × Fin d),
      |(co (θ ^ (j : ℕ) * y p.1) p.2 : ℝ)| ≤
        Real.exp (Y + (d + 1) * w153122 d * w439130.v896959.w627752 F) := by
    intro j p
    refine (w553513 _).trans (Real.exp_le_exp.2 ?_)
    have : w439130.v023688 (co (θ ^ (j : ℕ) * y p.1) p.2) ≤ w439130.v896959.w168457 (θ ^ (j : ℕ) * y p.1) +
        w153122 d * w439130.v896959.w627752 F :=
      hT.w430114 _ _
    have := mul_le_mul (Nat.cast_le.2 j.isLt.le) hθ (w779849 θ) d.cast_nonneg
    linarith [w137327 (θ ^ (j : ℕ)) (y p.1), w200685 θ j, hY p.1]
  have w307406 : ∀ j : Fin d, ∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 = 0 := by
    intro j
    refine Int.eq_zero_of_abs_lt_dvd (w157548 _ ?_) ?_
    · rw [AddSubgroup.mem_comap, w512511]
      refine ⟨Δ * θ ^ (j : ℕ), 0, fun i => ?_⟩
      rw [w792267, Pi.zero_apply, mul_zero, add_zero, mul_assoc, hT.w026292]
    · have : |∑ p : μ × Fin d, (l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2| < w := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (lt_of_le_of_lt ?_ hsize)
        calc ∑ p, |(l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2|
            ≤ ∑ _p : μ × Fin d, (B : ℝ) *
                Real.exp (Y + (d + 1) * w153122 d * w439130.v896959.w627752 F) := by
              gcongr with p
              rw [abs_mul]
              exact mul_le_mul (by exact_mod_cast hl p) (w734129 j p) (abs_nonneg _) (by positivity)
          _ = _ := by simp [mul_assoc]
      exact_mod_cast this
  obtain ⟨hsum, w713276⟩ := w367354 hT y l w307406
  by_contra w308160
  refine w713276 w308160 (hrel _ (fun i => ?_) hsum)
  have h := w119883 Finset.univ (fun a : Fin d => l (i, a) • w478021 f θ a)
    (B := Real.log B + ((d + 1) * w153122 d * w439130.v896959.w627752 F + d))
    (by linarith [Real.log_nonneg w885552, (d.cast_nonneg : (0 : ℝ) ≤ d)]) fun a _ => by
      linarith [w102211 (l (i, a)) (w478021 f θ a), w331432 hT a,
        w850587 w885552 (by exact_mod_cast hl (i, a))]
  rw [Finset.card_univ, Fintype.card_fin] at h
  linarith

theorem w693691 {d : ℕ} {θ : 𝓞 F}
    (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ))) (hd : finrank ℚ F = d)
    {μ : Type} [Fintype μ] [DecidableEq μ] (v : μ × Fin d → μ × Fin d → ℤ)
    (w573381 : (Matrix.of v).det ≠ 0) :
    ∃ e : μ → μ × Fin d, (Matrix.of fun k i => w430494 θ (v (e k)) i).det ≠ 0 := by
  classical
  let φ : (μ × Fin d → ℚ) →ₗ[ℚ] (μ → F) := LinearMap.pi fun i =>
    ∑ a : Fin d, (LinearMap.proj (i, a) : (μ × Fin d → ℚ) →ₗ[ℚ] ℚ).smulRight ((θ : F) ^ (a : ℕ))
  have hφ : ∀ m i, φ m i = ∑ a : Fin d, m (i, a) • (θ : F) ^ (a : ℕ) := fun m i => by simp [φ]
  have hinj : LinearMap.ker φ = ⊥ := LinearMap.ker_eq_bot'.2 fun m hm => funext fun p => by
    have h := congrFun hm p.1
    rw [hφ, Pi.zero_apply] at h
    exact Fintype.linearIndependent_iff.1 hind (fun a => m (p.1, a)) h p.2
  let r : μ × Fin d → (μ → F) := fun b => φ fun p => (v b p : ℚ)
  have hr : LinearIndependent ℚ r := by
    refine LinearIndependent.map' ?_ φ hinj
    have h : ((Int.castRingHom ℚ).mapMatrix (Matrix.of v)).det ≠ 0 := by
      rw [← RingHom.map_det, eq_intCast]
      exact Int.cast_ne_zero.2 w573381
    exact Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h.isUnit)
  have hcard : Fintype.card (μ × Fin d) = finrank ℚ (μ → F) := by
    simp [Module.finrank_pi_fintype, hd, Fintype.card_prod, mul_comm]
  have w477261 : ∀ z : μ → F, z ∈ Submodule.span F (Set.range r) := fun z =>
    Submodule.span_le_restrictScalars ℚ F _
      (by rw [hr.span_eq_top_of_card_eq_finrank' hcard]; trivial)
  obtain ⟨s, hs, w487726, hli⟩ := exists_linearIndependent F (Set.range r)
  let bs : Basis s F (μ → F) :=
    Basis.mk hli (by rw [Subtype.range_coe, w487726]; exact fun z _ => w477261 z)
  let e₀ : s ≃ μ := bs.indexEquiv (Pi.basisFun F μ)
  choose e he using fun k : μ => hs (e₀.symm k).2
  have w557112 := (Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 (hli.comp _ e₀.symm.injective))
  refine ⟨e, fun h0 => w557112.ne_zero ?_⟩
  have w841431 : (algebraMap (𝓞 F) F).mapMatrix (Matrix.of fun k i => w430494 θ (v (e k)) i) =
      Matrix.of fun k => ((e₀.symm k : s) : μ → F) := by
    ext k i
    rw [Matrix.of_apply, ← he k]
    simp [w792267, r, hφ, Rat.smul_def, zsmul_eq_mul]
  have h1 := congrArg (algebraMap (𝓞 F) F) h0
  rw [RingHom.map_det, w841431, map_zero] at h1
  exact h1

theorem w273342 (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ] : ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ),
      0 ≤ L → (∀ i, w439130.v896959.w168457 (y i) ≤ Y) → L + Y + C * w439130.v896959.w627752 F ≤ Real.log w →
      (∀ c : μ → 𝓞 F, (∀ i, w439130.v896959.w168457 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
      ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
        (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
          w439130.v896959.w168457 (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * w439130.v896959.w627752 F ∧
          w439130.v896959.w168457 (t b) ≤ 2 * Real.log w ∧ w439130.v896959.w168457 (v b i) ≤ 2 * Real.log w := by
  classical
  obtain ⟨w230289, w050874⟩ := w738828 d
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (w153122 d : ℝ)
  set C₁ : ℝ := (d + 1) * K + 2 * d + M + 2 with hC₁
  set C₂ : ℝ := max w230289 0
  refine ⟨C₁ + d * K + 3 * M + 2 * d + C₂ + 3, fun F _ _ hd y w L Y hL hY hw hrel => ?_⟩
  set C : ℝ := C₁ + d * K + 3 * M + 2 * d + C₂ + 3 with hC
  set D : ℝ := w439130.v896959.w627752 F
  have hD1 : 1 ≤ D := w421693
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have w646646 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hCD : C * D = C₁ * D + d * K * D + 3 * M * D + 2 * d * D + C₂ * D + 3 * D := by
    rw [hC]; ring
  have w073390 : (d + 1) * K * D + (2 * d + M + 2) ≤ C₁ * D := by
    rw [hC₁]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * d + M + 2) (sub_nonneg.2 hD1)]
  have w483366 : 0 ≤ C₁ * D := le_trans (by positivity) w073390
  have w682920 : (M : ℝ) ≤ M * D := le_mul_of_one_le_right w646646 hD1
  have w811978 : (d : ℝ) ≤ d * D := le_mul_of_one_le_right w579870 hD1
  have w118070 : 0 ≤ d * K * D := by positivity
  have w453467 : w230289 * D ≤ C₂ * D := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have w159791 : 0 ≤ C₂ * D := mul_nonneg (le_max_right _ _) (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i₀⟩⟩
  · exact ⟨0, 0, by simp, isEmptyElim⟩
  have w597482 : 0 ≤ Y := (w779849 (y i₀)).trans (hY i₀)
  have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.2 fun h => by simp [h] at hw; linarith
  have w447218 : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have w463900 : 0 ≤ Real.log w := Real.log_nonneg w447218
  set B : ℕ := ⌊Real.exp (L - C₁ * D)⌋₊
  obtain hB0 | hB1 := Nat.eq_zero_or_pos B
  ·
    have w274997 : L < C₁ * D := by
      have := Nat.floor_eq_zero.1 hB0
      rw [← Real.exp_zero, Real.exp_lt_exp] at this
      linarith
    have w815067 : w439130.v896959.w168457 (w : 𝓞 F) = Real.log w := by
      have := w337652 (F := F) w
      rwa [Int.cast_natCast, w154764 hw1] at this
    refine ⟨0, fun b i => (1 : Matrix μ μ (𝓞 F)) b i, ?_, fun b i => ?_⟩
    · have : (Matrix.of fun b i => (0 : μ → 𝓞 F) b * y i + w * (1 : Matrix μ μ (𝓞 F)) b i) =
          (w : 𝓞 F) • (1 : Matrix μ μ (𝓞 F)) := by
        ext b i
        simp
      rw [this, Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ (by exact_mod_cast (by omega : w ≠ 0))
    · obtain rfl | h := eq_or_ne b i
      · simp only [Pi.zero_apply, zero_mul, zero_add, Matrix.one_apply_eq, mul_one, w815067, w214858,
          w915336]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
      · simp only [Pi.zero_apply, zero_mul, zero_add, Matrix.one_apply_ne h, mul_zero, w214858]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
  have w885552 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have w896707 : (B : ℝ) ≤ Real.exp (L - C₁ * D) := Nat.floor_le (Real.exp_pos _).le
  have w120725 : Real.exp (L - C₁ * D) < B + 1 := Nat.lt_floor_add_one _
  obtain ⟨θ, f, Δ, co, hT⟩ := w661453 F d hd
  have hθ : w439130.v896959.w168457 θ ≤ K * D := hT.w231143
  have hsize : (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) < w := calc
    _ ≤ Real.exp M * Real.exp (L - C₁ * D) * Real.exp (Y + (d + 1) * K * D) := by
        gcongr
        linarith [Real.add_one_le_exp (M : ℝ)]
    _ = Real.exp (M + (L - C₁ * D) + (Y + (d + 1) * K * D)) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ < Real.exp (Real.log w) := Real.exp_lt_exp.2 (by linarith)
    _ = w := Real.exp_log (by linarith)
  have w740289 : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by
    linarith [(Real.log_le_iff_le_exp (by linarith)).2 w896707]
  have hU : ∀ m : μ × Fin d → ℤ,
      (w : ℤ) • m ∈ (w489593 y w).comap (w430494 (d := d) θ) := by
    intro m
    rw [AddSubgroup.mem_comap, w512511, map_zsmul]
    exact ⟨0, w430494 θ m, fun i => by simp⟩
  obtain ⟨v, w973153, w557112, w144868⟩ := w495598
    w334263 (μ × Fin d) _ w B (by omega) hB1 hU
    (w278058 hT y w B hB1 hY hsize w740289 hrel)
  rw [← hM] at w144868
  obtain ⟨e, he⟩ := w693691 (w960799.w011639 d θ
      hT.linearIndependent) hd v w557112
  choose P U hP using fun k => (w512511 y w _).1 (AddSubgroup.mem_comap.1 (w973153 (e k)))
  choose T w334259 w764600 using fun k => w050874 F hd (P k) w (by exact_mod_cast (by omega : w ≠ 0))
  choose Q hQ using w334259
  have hentry : ∀ k i, T k * y i + w * (U k i + Q k * y i) = w430494 θ (v (e k)) i := by
    intro k i
    rw [← hP k i]
    linear_combination (-(y i)) * (by simpa using hQ k : P k - T k = w * Q k)
  have hsq : √((M : ℝ) / B) ≤ Real.exp (M + (C₁ * D - L) / 2) := by
    rw [show (M : ℝ) + (C₁ * D - L) / 2 = (2 * M + (C₁ * D - L)) / 2 by ring, Real.exp_half]
    gcongr
    rw [div_le_iff₀ (by linarith), Real.exp_add]
    have hu := Real.exp_pos (C₁ * D - L)
    have huv : Real.exp (C₁ * D - L) * Real.exp (L - C₁ * D) = 1 := by rw [← Real.exp_add]; simp
    have h2 : 1 ≤ 2 * (Real.exp (C₁ * D - L) * B) := by
      linarith [mul_lt_mul_of_pos_left w120725 hu, mul_le_mul_of_nonneg_left w885552 hu.le]
    linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * (M : ℝ)))
      (by positivity : 0 ≤ Real.exp (C₁ * D - L) * B), mul_le_mul_of_nonneg_left h2 w646646]
  have w786434 : ∀ k i,
      w439130.v896959.w168457 (w430494 θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) * D := by
    intro k i
    have w357609 : ∀ p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C₁ * D - L) / 2) := by
      intro p
      refine (w144868 (e k) p).trans ?_
      rw [show Real.log w + 2 * M + (C₁ * D - L) / 2 = Real.log w + M + (M + (C₁ * D - L) / 2)
        by ring, Real.exp_add, Real.exp_add, Real.exp_log (by linarith), mul_assoc]
      gcongr
      exact Real.add_one_le_exp _
    have := w032456 θ (v (e k)) i (by linarith) fun a => w357609 (i, a)
    have := mul_le_mul_of_nonneg_left hθ w579870
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, by simpa only [hentry] using he, fun k i => ?_⟩
  have w857782 : w439130.v896959.w168457 (T k) ≤ Real.log w + w230289 * D := by simpa only [w154764 hw1] using w764600 k
  have w083031 : w439130.v896959.w168457 (T k * y i) ≤ Real.log w + w230289 * D + Y := by
    linarith [w137327 (T k) (y i), hY i]
  refine ⟨by rw [hentry]; linarith [w786434 k i], by linarith, ?_⟩
  have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = w430494 θ (v (e k)) i + -(T k * y i) := by
    rw [← hentry]; ring
  have h1 := w571427 hw1 (U k i + Q k * y i)
  have h2 := w608365 (w430494 θ (v (e k)) i) (-(T k * y i))
  rw [w223511, ← hsub] at h2
  have h3 : max (w439130.v896959.w168457 (w430494 θ (v (e k)) i)) (w439130.v896959.w168457 (T k * y i)) ≤
      2 * Real.log w - 1 :=
    max_le (by linarith [w786434 k i]) (by linarith)
  linarith

end w403962.w487073.v801307
