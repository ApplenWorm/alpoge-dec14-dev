module
public import P.M97636

@[expose] public section

noncomputable section
namespace w439130.V.v801307.w962366
open NumberField Module Polynomial
open w439130.v896959 (w168457 w627752)

variable {F : Type} [Field F] [NumberField F]

def w430494 {d : ℕ} {μ : Type} (θ : 𝓞 F) : (μ × Fin d → ℤ) →+ (μ → 𝓞 F) where
  toFun m i := ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ)
  map_zero' := by funext i; simp
  map_add' m m' := by funext i; simp [add_smul, Finset.sum_add_distrib]

omit [NumberField F] in
theorem w792267 {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) :
    w430494 θ m i = ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ) := rfl

def w489593 {μ : Type} (y : μ → 𝓞 F) (w : ℕ) : AddSubgroup (μ → 𝓞 F) :=
  (AddMonoidHom.mk' (fun p : 𝓞 F × (μ → 𝓞 F) => fun i => p.1 * y i + (w : 𝓞 F) * p.2 i)
    (fun p q => by funext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)).range

omit [NumberField F] in
theorem w512511 {μ : Type} (y : μ → 𝓞 F) (w : ℕ) (z : μ → 𝓞 F) :
    z ∈ w489593 y w ↔ ∃ t : 𝓞 F, ∃ v : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * v i = z i := by
  unfold w489593
  rw [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨⟨t, v⟩, h⟩
    exact ⟨t, v, fun i => congrFun h i⟩
  · rintro ⟨t, v, h⟩
    exact ⟨⟨t, v⟩, funext h⟩

theorem w903329 {n : ℤ} {E : ℝ} (hE : 0 ≤ E) (h : |(n : ℝ)| ≤ Real.exp E) : v023688 n ≤ E := by
  have := w850587 (Real.one_le_exp hE) h
  rwa [Real.log_exp] at this

section Laws
variable (w727006 : w291650)
include w727006

theorem w571427 {w : ℕ} (hw : 1 ≤ w) (x : 𝓞 F) : w168457 x ≤ w168457 ((w : 𝓞 F) * x) := by
  have h0 := w779849 w727006 ((w : 𝓞 F) * x)
  rw [w763320 w727006 x h0]
  intro σ
  have h1 := (w763320 w727006 ((w : 𝓞 F) * x) h0).mp le_rfl σ
  have h2 : σ (((w : 𝓞 F) * x : 𝓞 F) : F) = w * σ (x : F) := by
    rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  have h3 : 0 ≤ σ (x : F) := by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _
  have h4 : σ (x : F) ≤ w * σ (x : F) := le_mul_of_one_le_left h3 (by exact_mod_cast hw)
  linarith

theorem w032456 {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) {E : ℝ} (hE : 0 ≤ E)
    (hm : ∀ a, |(m (i, a) : ℝ)| ≤ Real.exp E) : w168457 (w430494 θ m i) ≤ E + d * w168457 θ + d := by
  rw [w792267]
  have w965683 := w779849 w727006 θ
  have w220495 : ∀ a ∈ (Finset.univ : Finset (Fin d)), w168457 (m (i, a) • θ ^ (a : ℕ)) ≤ E + d * w168457 θ := by
    intro a _
    have h1 := w102211 w727006 (m (i, a)) (θ ^ (a : ℕ))
    have h2 := w903329 hE (hm a)
    have h3 := w200685 w727006 θ a
    have h4 : (a : ℝ) * w168457 θ ≤ d * w168457 θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) w965683
    linarith
  have hnn : 0 ≤ E + d * w168457 θ := by
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) w965683
    linarith
  have h := w119883 w727006 Finset.univ _ hnn w220495
  rwa [Finset.card_univ, Fintype.card_fin] at h

theorem w331432 {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : w942775 F d θ f Δ co) (a : ℕ) : w168457 (w478021 f θ a) ≤ (d + 1) * w066321 d * w627752 F + d := by
  unfold w478021
  have hD : 1 ≤ w627752 F := w421693 w727006
  have hθ : w168457 θ ≤ w066321 d * w627752 F := hT.hθ
  have w965683 := w779849 w727006 θ
  have w220495 : ∀ i ∈ Finset.range (f.natDegree - a),
      w168457 (f.coeff (a + 1 + i) • θ ^ i) ≤ (d + 1) * w066321 d * w627752 F := by
    intro i hi
    rw [Finset.mem_range, hT.w351132] at hi
    have h1 := w102211 w727006 (f.coeff (a + 1 + i)) (θ ^ i)
    have h2 : v023688 (f.coeff (a + 1 + i)) ≤ w066321 d * w627752 F := hT.w769716 (a + 1 + i)
    have h3 := w200685 w727006 θ i
    have h4 : (i : ℝ) * w168457 θ ≤ d * (w066321 d * w627752 F) :=
      mul_le_mul (by exact_mod_cast (by omega : i ≤ d)) hθ w965683 (Nat.cast_nonneg _)
    linarith
  have hnn : 0 ≤ (d + 1) * (w066321 d : ℝ) * w627752 F :=
    mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (by linarith)
  have h := w119883 w727006 _ _ hnn w220495
  rw [Finset.card_range] at h
  have : ((f.natDegree - a : ℕ) : ℝ) ≤ d := by rw [hT.w351132]; exact_mod_cast Nat.sub_le d a
  linarith

theorem w278058 {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : w942775 F d θ f Δ co) {μ : Type} [Fintype μ] (y : μ → 𝓞 F) (w B : ℕ) {L Y : ℝ} (hB : 1 ≤ B)
    (hY : ∀ i, w168457 (y i) ≤ Y)
    (hsize : (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * w066321 d * w627752 F) < w)
    (w740289 : Real.log B + (d + 1) * w066321 d * w627752 F + 2 * d ≤ L)
    (hrel : ∀ c : μ → 𝓞 F, (∀ i, w168457 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) :
    w966260.Core.w473657 ((w489593 y w).comap (w430494 (d := d) θ)) w B := by
  classical
  intro l hl w157548
  have hD : 1 ≤ w627752 F := w421693 w727006
  have hθ : w168457 θ ≤ w066321 d * w627752 F := hT.hθ
  have w965683 := w779849 w727006 θ
  have w885552 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have w307406 : ∀ j : Fin d, ∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 = 0 := by
    intro j
    have hmem : (fun p : μ × Fin d => co (θ ^ (j : ℕ) * y p.1) p.2) ∈
        (w489593 y w).comap (w430494 (d := d) θ) := by
      rw [AddSubgroup.mem_comap, w512511]
      refine ⟨(Δ : 𝓞 F) * θ ^ (j : ℕ), 0, fun i => ?_⟩
      rw [w792267, Pi.zero_apply, mul_zero, add_zero]
      show (Δ : 𝓞 F) * θ ^ (j : ℕ) * y i = ∑ a : Fin d, co (θ ^ (j : ℕ) * y i) a • θ ^ (a : ℕ)
      rw [← hT.coord]
      ring
    have w672845 := w157548 _ hmem
    apply Int.eq_zero_of_abs_lt_dvd w672845
    have hm : ∀ p : μ × Fin d,
        |(co (θ ^ (j : ℕ) * y p.1) p.2 : ℝ)| ≤ Real.exp (Y + (d + 1) * w066321 d * w627752 F) := by
      intro p
      refine (w553513 _).trans (Real.exp_le_exp.mpr ?_)
      have h1 : v023688 (co (θ ^ (j : ℕ) * y p.1) p.2) ≤ w168457 (θ ^ (j : ℕ) * y p.1) + w066321 d * w627752 F :=
        hT.w292465 (θ ^ (j : ℕ) * y p.1) p.2
      have h2 := w137327 w727006 (θ ^ (j : ℕ)) (y p.1)
      have h3 := w200685 w727006 θ j
      have h4 : (j : ℝ) * w168457 θ ≤ d * (w066321 d * w627752 F) :=
        mul_le_mul (by exact_mod_cast j.isLt.le) hθ w965683 (Nat.cast_nonneg _)
      have h5 := hY p.1
      linarith
    have hsum : |((∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 : ℤ) : ℝ)| < w := by
      push_cast
      refine lt_of_le_of_lt ?_ hsize
      calc |∑ p : μ × Fin d, (l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2|
          ≤ ∑ p : μ × Fin d, |(l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : μ × Fin d, (B : ℝ) * Real.exp (Y + (d + 1) * w066321 d * w627752 F) := by
            refine Finset.sum_le_sum (fun p _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (by exact_mod_cast hl p) (hm p) (abs_nonneg _) (Nat.cast_nonneg _)
        _ = (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * w066321 d * w627752 F) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    exact_mod_cast hsum
  obtain ⟨w022392, w713276⟩ := w367354 hT y l w307406
  by_contra w308160
  apply w713276 w308160
  apply hrel _ _ w022392
  intro i
  have w220495 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      w168457 (l (i, a) • w478021 f θ a) ≤ Real.log B + ((d + 1) * w066321 d * w627752 F + d) := by
    intro a _
    have h1 := w102211 w727006 (l (i, a)) (w478021 f θ a)
    have h2 : v023688 (l (i, a)) ≤ Real.log B := w850587 w885552 (by exact_mod_cast hl (i, a))
    have h3 := w331432 w727006 hT a
    linarith
  have hnn : 0 ≤ Real.log B + ((d + 1) * w066321 d * w627752 F + d) := by
    have h1 := Real.log_nonneg w885552
    have h2 : 0 ≤ (d + 1) * (w066321 d : ℝ) * w627752 F :=
      mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (by linarith)
    have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h := w119883 w727006 Finset.univ _ hnn w220495
  rw [Finset.card_univ, Fintype.card_fin] at h
  linarith

end Laws

theorem w693691 {d : ℕ} {θ : 𝓞 F}
    (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ))) (hd : finrank ℚ F = d)
    {μ : Type} [Fintype μ] [DecidableEq μ] (v : μ × Fin d → μ × Fin d → ℤ) (w573381 : (Matrix.of v).det ≠ 0) :
    ∃ e : μ → μ × Fin d, (Matrix.of fun k i => w430494 θ (v (e k)) i).det ≠ 0 := by
  classical
  let φQ : (μ × Fin d → ℚ) →ₗ[ℚ] (μ → F) := LinearMap.pi fun i =>
    ∑ a : Fin d, (LinearMap.proj (i, a) : (μ × Fin d → ℚ) →ₗ[ℚ] ℚ).smulRight ((θ : F) ^ (a : ℕ))
  have w985744 : ∀ m i, φQ m i = ∑ a : Fin d, m (i, a) • (θ : F) ^ (a : ℕ) := by
    intro m i
    simp [φQ]
  have hinj : Function.Injective φQ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    funext p
    have h := congrFun hm p.1
    rw [w985744, Pi.zero_apply] at h
    exact Fintype.linearIndependent_iff.mp hind (fun a => m (p.1, a)) h p.2
  let q : μ × Fin d → μ × Fin d → ℚ := fun b p => (v b p : ℚ)
  have hq : LinearIndependent ℚ q := by
    have h1 : ((Int.castRingHom ℚ).mapMatrix (Matrix.of v)).det ≠ 0 := by
      rw [← RingHom.map_det, eq_intCast]
      exact Int.cast_ne_zero.mpr w573381
    exact Matrix.linearIndependent_rows_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit h1))
  let r : μ × Fin d → (μ → F) := fun b => φQ (q b)
  have hr : LinearIndependent ℚ r := hq.map' φQ (LinearMap.ker_eq_bot.mpr hinj)
  have hcard : Fintype.card (μ × Fin d) = finrank ℚ (μ → F) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, hd, Fintype.card_prod,
      Fintype.card_fin]
  have w330226 : Submodule.span ℚ (Set.range r) = ⊤ := hr.span_eq_top_of_card_eq_finrank' hcard
  have w853819 : ∀ z : μ → F, z ∈ Submodule.span F (Set.range r) := by
    intro z
    have hz : z ∈ Submodule.span ℚ (Set.range r) := by rw [w330226]; trivial
    exact Submodule.span_le_restrictScalars ℚ F (Set.range r) hz
  obtain ⟨s, hs, w477261, hli⟩ := exists_linearIndependent F (Set.range r)
  let bs : Basis s F (μ → F) := Basis.mk hli (by
    rw [Subtype.range_coe, w477261]
    intro z _
    exact w853819 z)
  let e0 : s ≃ μ := bs.indexEquiv (Pi.basisFun F μ)
  have hmem : ∀ k : μ, ∃ b, r b = ((e0.symm k : s) : μ → F) := fun k => hs (e0.symm k).2
  choose e he using hmem
  refine ⟨e, ?_⟩
  have w382661 : LinearIndependent F (fun k : μ => ((e0.symm k : s) : μ → F)) := hli.comp _ e0.symm.injective
  have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp w382661
  have w821403 := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have w841431 : (algebraMap (𝓞 F) F).mapMatrix (Matrix.of fun k i => w430494 θ (v (e k)) i) =
      Matrix.of fun k => ((e0.symm k : s) : μ → F) := by
    ext k i
    rw [Matrix.of_apply, ← he k]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, w792267, map_sum,
      map_pow, r, w985744, q, Rat.smul_def, Rat.cast_intCast, zsmul_eq_mul, RingOfIntegers.coe_eq_algebraMap,
      map_mul, map_intCast]
  intro h0
  apply w821403.ne_zero
  have h1 : (algebraMap (𝓞 F) F) (Matrix.of fun k i => w430494 θ (v (e k)) i).det = 0 := by rw [h0, map_zero]
  rw [RingHom.map_det, w841431] at h1
  exact h1

theorem w967700 (w727006 : w291650) (indep : w966260.Core.w198181)
    (residue : w210387) : w650853 := by
  intro d μ _ _
  classical
  obtain ⟨w230289, w050874⟩ := residue d
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (w066321 d : ℝ) with hK
  set C1 : ℝ := (d + 1) * K + 2 * d + M + 2 with w821773
  set w087687 : ℝ := max w230289 0 with w061572
  refine ⟨C1 + d * K + 3 * M + 2 * d + w087687 + 3, ?_⟩
  intro F _ _ hd y w L Y hL hY hw hrel
  set C : ℝ := C1 + d * K + 3 * M + 2 * d + w087687 + 3 with hC
  set D : ℝ := w627752 F with w134855
  have hD : 1 ≤ D := w421693 w727006
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have w646646 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have w854885 : 0 ≤ w087687 := le_max_right _ _
  have w300612 : w230289 ≤ w087687 := le_max_left _ _
  have w881256 : (d + 1) * K * D + (2 * d + M + 2) ≤ C1 * D := by
    have := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2 * d + M + 2 by positivity)
    rw [w821773]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0) (show (0 : ℝ) ≤ D - 1 by linarith)]
  have w786837 : 0 ≤ C1 * D := by
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0) (show (0 : ℝ) ≤ D by linarith)
    linarith
  have w272381 : C * D = C1 * D + d * K * D + 3 * M * D + 2 * d * D + w087687 * D + 3 * D := by rw [hC]; ring
  have w682920 : (M : ℝ) ≤ M * D := le_mul_of_one_le_right w646646 hD
  have w811978 : (d : ℝ) ≤ d * D := le_mul_of_one_le_right w579870 hD
  have w118070 : 0 ≤ d * K * D := mul_nonneg (mul_nonneg w579870 hK0) (by linarith)
  have w453467 : w230289 * D ≤ w087687 * D := mul_le_mul_of_nonneg_right w300612 (by linarith)
  have w271370 : 0 ≤ w087687 * D := mul_nonneg w854885 (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i0⟩⟩
  · refine ⟨fun _ => 0, fun _ _ => 0, ?_, fun b => isEmptyElim b⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have w597482 : 0 ≤ Y := (w779849 w727006 (y i0)).trans (hY i0)
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exfalso
      rw [h, Nat.cast_zero, Real.log_zero] at hw
      linarith
    · exact h
  have w447218 : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have w725344 : Real.exp (Real.log w) = w := Real.exp_log (by linarith)
  have hw0 : (w : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have w815067 : w168457 (w : 𝓞 F) = Real.log w := by
    have := w337652 w727006 (F := F) (w : ℤ)
    rwa [Int.cast_natCast, w154764 hw1] at this
  have w823810 : 0 ≤ Real.log w := Real.log_nonneg w447218
  set B : ℕ := ⌊Real.exp (L - C1 * D)⌋₊ with w332491
  rcases Nat.eq_zero_or_pos B with hB0 | w633376
  ·
    have w274997 : L < C1 * D := by
      have h1 := Nat.floor_eq_zero.mp hB0
      have h2 : L - C1 * D < 0 := Real.exp_lt_exp.mp (by rw [Real.exp_zero]; exact h1)
      linarith
    refine ⟨fun _ => 0, fun b i => if b = i then 1 else 0, ?_, ?_⟩
    · have hdiag : (Matrix.of fun b i => (0 : 𝓞 F) * y i + (w : 𝓞 F) * (if b = i then 1 else 0)) =
          Matrix.diagonal (fun _ => (w : 𝓞 F)) := by
        ext b i
        by_cases w521748 : b = i
        · simp [w521748]
        · simp [w521748, Matrix.diagonal_apply_ne _ w521748]
      simp only
      rw [hdiag, Matrix.det_diagonal, Finset.prod_const]
      exact pow_ne_zero _ hw0
    · intro b i
      simp only
      refine ⟨?_, ?_, ?_⟩
      · by_cases w521748 : b = i
        · rw [if_pos w521748, zero_mul, zero_add, mul_one, w815067]
          linarith
        · rw [if_neg w521748, zero_mul, zero_add, mul_zero, w214858 w727006]
          linarith
      · rw [w214858 w727006]
        linarith
      · by_cases w521748 : b = i
        · rw [if_pos w521748, w915336 w727006]
          linarith
        · rw [if_neg w521748, w214858 w727006]
          linarith
  have hB1 : 1 ≤ B := w633376
  have w885552 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have w896707 : (B : ℝ) ≤ Real.exp (L - C1 * D) := Nat.floor_le (Real.exp_pos _).le
  have w120725 : Real.exp (L - C1 * D) < B + 1 := Nat.lt_floor_add_one _
  have w837082 : Real.log B ≤ L - C1 * D := (Real.log_le_iff_le_exp (by linarith)).mpr w896707
  obtain ⟨θ, f, Δ, co, hT⟩ := w554632 F d hd
  have hθ : w168457 θ ≤ K * D := hT.hθ
  have w965683 := w779849 w727006 θ
  have hind := w872479.w074824 d θ hT.indep
  have w740289 : Real.log B + (d + 1) * w066321 d * w627752 F + 2 * d ≤ L := by
    have : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by linarith
    exact this
  have hsize : (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * w066321 d * w627752 F) < w := by
    have h1 : (M : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp (M : ℝ)]
    have h2 : (M : ℝ) * B ≤ Real.exp M * Real.exp (L - C1 * D) :=
      mul_le_mul h1 w896707 (by linarith) (Real.exp_pos _).le
    have h3 : (M : ℝ) + (L - C1 * D) + (Y + (d + 1) * K * D) < Real.log w := by linarith
    calc (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * w066321 d * w627752 F)
        = (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) := rfl
      _ ≤ Real.exp M * Real.exp (L - C1 * D) * Real.exp (Y + (d + 1) * K * D) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (M + (L - C1 * D) + (Y + (d + 1) * K * D)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ < Real.exp (Real.log w) := Real.exp_lt_exp.mpr h3
      _ = w := w725344
  have w654747 := w278058 w727006 hT y w B hB1 hY hsize w740289 hrel
  have hU : ∀ m : μ × Fin d → ℤ, (w : ℤ) • m ∈ (w489593 y w).comap (w430494 (d := d) θ) := by
    intro m
    rw [AddSubgroup.mem_comap, w512511]
    refine ⟨0, w430494 θ m, fun i => ?_⟩
    rw [zero_mul, zero_add, w792267, w792267, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  obtain ⟨v, w973153, w557112, w144868⟩ := indep (μ × Fin d) ((w489593 y w).comap (w430494 (d := d) θ)) w B
    (by omega) (by omega) hU w654747
  rw [← hM] at w144868
  obtain ⟨e, he⟩ := w693691 hind hd v w557112
  have w787427 : ∀ k : μ, ∃ t : 𝓞 F, ∃ u : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * u i = w430494 θ (v (e k)) i := by
    intro k
    have := w973153 (e k)
    rwa [AddSubgroup.mem_comap, w512511] at this
  choose P U hP using w787427
  have hres : ∀ k : μ, ∃ t : 𝓞 F, ((w : ℤ) : 𝓞 F) ∣ P k - t ∧ w168457 t ≤ v023688 (w : ℤ) + w230289 * D :=
    fun k => w050874 F hd (P k) (w : ℤ) (by exact_mod_cast (by omega : w ≠ 0))
  choose T w334259 w764600 using hres
  choose Q hQ using w334259
  have hentry : ∀ k i, T k * y i + (w : 𝓞 F) * (U k i + Q k * y i) = w430494 θ (v (e k)) i := by
    intro k i
    have h1 := hP k i
    have h2 := hQ k
    rw [Int.cast_natCast] at h2
    rw [← h1]
    linear_combination (-(y i)) * h2
  have w357609 : ∀ k p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
    intro k p
    refine (w144868 (e k) p).trans ?_
    set z : ℝ := M + (C1 * D - L) / 2 with hz
    have hsq : Real.sqrt ((M : ℝ) / B) ≤ Real.exp z := by
      rw [← Real.sqrt_sq (Real.exp_pos z).le]
      apply Real.sqrt_le_sqrt
      have e1 : Real.exp z ^ 2 = Real.exp (2 * M) * Real.exp (C1 * D - L) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hz]
        ring
      have e2 : Real.exp (L - C1 * D) * Real.exp (C1 * D - L) = 1 := by
        rw [← Real.exp_add]
        simp
      have w694113 : 2 * (M : ℝ) + 1 ≤ Real.exp (2 * M) := by linarith [Real.add_one_le_exp (2 * (M : ℝ))]
      have hu := Real.exp_pos (C1 * D - L)
      have h5 : 1 ≤ 2 * B * Real.exp (C1 * D - L) := by
        have w899229 : Real.exp (L - C1 * D) ≤ 2 * B := by linarith
        have w833991 := mul_le_mul_of_nonneg_right w899229 hu.le
        linarith
      rw [e1, div_le_iff₀ (by linarith)]
      have w911673 : (M : ℝ) ≤ M * (2 * B * Real.exp (C1 * D - L)) := le_mul_of_one_le_right w646646 h5
      have w376869 : 0 ≤ Real.exp (C1 * D - L) * B := by positivity
      have h7 : (2 * M + 1) * (Real.exp (C1 * D - L) * B) ≤ Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) :=
        mul_le_mul_of_nonneg_right w694113 w376869
      have w033666 : (2 * (M : ℝ) + 1) * (Real.exp (C1 * D - L) * B) =
          M * (2 * B * Real.exp (C1 * D - L)) + Real.exp (C1 * D - L) * B := by ring
      have w574061 : Real.exp (2 * M) * Real.exp (C1 * D - L) * B =
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) := by ring
      rw [w574061]
      linarith
    have h1 : (M : ℝ) + 1 ≤ Real.exp M := Real.add_one_le_exp _
    have h2 : ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B) ≤ Real.exp M * Real.exp z :=
      mul_le_mul h1 hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le
    calc (w : ℝ) * (((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B))
        ≤ Real.exp (Real.log w) * (Real.exp M * Real.exp z) := by
          rw [w725344]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [hz]
          ring
  have w786434 : ∀ k i, w168457 (w430494 θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) * D := by
    intro k i
    have w076856 : 0 ≤ Real.log w + 2 * M + (C1 * D - L) / 2 := by linarith
    have h1 := w032456 w727006 θ (v (e k)) i w076856 (fun a => w357609 k (i, a))
    have h2 : (d : ℝ) * w168457 θ ≤ d * (K * D) := mul_le_mul_of_nonneg_left hθ w579870
    have h3 : (C - 1) * D = C * D - D := by ring
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, ?_, ?_⟩
  · have w841431 : (Matrix.of fun k i => T k * y i + (w : 𝓞 F) * (U k i + Q k * y i)) =
        Matrix.of fun k i => w430494 θ (v (e k)) i := by
      exact Matrix.ext fun k i => hentry k i
    rw [w841431]
    exact he
  · intro k i
    have w857782 : w168457 (T k) ≤ Real.log w + w230289 * D := by
      have := w764600 k
      rwa [w154764 hw1] at this
    have w083031 : w168457 (T k * y i) ≤ Real.log w + w230289 * D + Y := by
      linarith [w137327 w727006 (T k) (y i), hY i]
    refine ⟨?_, ?_, ?_⟩
    · rw [hentry]
      have := w786434 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      linarith
    · linarith
    · have hmul := w571427 w727006 hw1 (U k i + Q k * y i)
      have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = w430494 θ (v (e k)) i + -(T k * y i) := by
        rw [← hentry]
        ring
      have h1 := w608365 w727006 (w430494 θ (v (e k)) i) (-(T k * y i))
      rw [w223511 w727006] at h1
      have h2 := w786434 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      have h4 : max (w168457 (w430494 θ (v (e k)) i)) (w168457 (T k * y i)) ≤
          max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + w230289 * D + Y) := max_le_max h2 w083031
      rw [hsub] at hmul
      have h5 : max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + w230289 * D + Y) + 1 ≤ 2 * Real.log w := by
        rcases max_cases (Real.log w - L / 2 + (C - 1) * D) (Real.log w + w230289 * D + Y) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [h] <;> linarith
      linarith

end w439130.V.v801307.w962366

namespace w439130.V.v801307
open w962366

theorem w191250 : w504554 := fun w727006 indep =>
  ⟨w687048 w727006, w967700 w727006 indep (w687048 w727006)⟩

end w439130.V.v801307
