import Mathlib
import P.M34023
import P.M54608
import P.M47671

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open MvPolynomial w099071 w211692 w160848 w211692.Z.w510069
open w211692.Z (w608633 v088177 w754429)

namespace w510821.w860629

noncomputable section

theorem w262600 {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
    (z : ℂ) (P : Polynomial ℂ) (hP : P ≠ 0) (hc : ∀ j, P.coeff j ∈ K0) (hz : P.eval z = 0) :
    IsAlgebraic E z ∧ (minpoly E z).natDegree ≤ Module.finrank E K0 * P.natDegree := by
  have hl : P ∈ Polynomial.lifts (algebraMap K0 ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun j => ⟨⟨_, hc j⟩, rfl⟩
  obtain ⟨P', rfl⟩ := (Polynomial.mem_lifts _).1 hl
  have w928189 : P' ≠ 0 := fun h => hP (by rw [h, Polynomial.map_zero])
  have hz' : Polynomial.aeval z P' = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz
  have halg : IsAlgebraic K0 z := ⟨P', w928189, hz'⟩
  have hint : IsIntegral K0 z := halg.isIntegral
  have : FiniteDimensional K0 (IntermediateField.adjoin K0 {z}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have h := w099071.C.w066518.w242273 K0 (IntermediateField.adjoin K0 {z}) z
    (IntermediateField.mem_adjoin_simple_self K0 z)
  refine ⟨h.1, h.2.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [IntermediateField.adjoin.finrank hint,
    Polynomial.natDegree_map_eq_of_injective (algebraMap K0 ℂ).injective]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K0 z hz') w928189

theorem w597489 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (w413139 : Finset (MvPolynomial (Fin n) K0))
    (T w145145 : Finset (Fin n)) (a : Fin n → Fin n) (ε w068218 : ℝ)
    (w755951 : ∀ T' : ℝ, 1 ≤ T' → ∀ w421579 : Finset (Fin n → ℂ),
      (∀ z ∈ w421579, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
          w211692.w046545 (w754429 w413139) a w145145 g z) →
      w068218 * T' ^ ε < (w421579.card : ℝ) → ∃ p ∈ w421579, v757291 (w754429 w413139) a w145145 p)
    (w253539 : Fin n → ℂ) (hfd : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range w253539)))
    (w800729 : v088177 T w145145 a w253539) (w391614 : ∀ F ∈ w413139, MvPolynomial.aeval w253539 F = 0)
    (w403459 : Fin n → ℕ) (X : ℝ) (hX : 1 ≤ X)
    (hrel : ∀ i, w099071.w528275 (w403459 i) (w253539 (a i)) (w253539 i)) (w205478 : ∀ i ∈ w145145, 2 ≤ w403459 i)
    (hNX : ∀ i, (w403459 i : ℝ) ≤ X)
    (hineq : w068218 * (10 * X ^ 2) ^ ε <
      (Module.finrank K0 (IntermediateField.adjoin K0 (Set.range w253539)) : ℝ)) :
    ∃ (σ : ℂ →ₐ[K0] ℂ) (p : Fin n → ℂ), (∀ i, 0 < (p i).im) ∧ v757291 (w754429 w413139) a w145145 p ∧
      w211692.w289926 p = fun i => σ (w253539 i) := by
  classical
  set L := IntermediateField.adjoin K0 (Set.range w253539) with w842274
  have w857003 : ∀ i, w253539 i ∈ L := fun i => IntermediateField.subset_adjoin K0 _ ⟨i, rfl⟩
  let w626597 : (L →ₐ[K0] ℂ) → Fin n → ℂ := fun ι i => ι ⟨w253539 i, w857003 i⟩
  have w855606 : ∀ ι : L →ₐ[K0] ℂ, ∃ σ : ℂ →ₐ[K0] ℂ, w626597 ι = fun i => σ (w253539 i) := by
    intro ι
    have : Algebra.IsAlgebraic K0 L := Algebra.IsAlgebraic.of_finite K0 L
    obtain ⟨σ, hσ⟩ := w099071.C.w643184.1 K0 L (L.val) ι
    exact ⟨σ, funext fun i => (congrArg (fun f : L →ₐ[K0] ℂ => f ⟨w253539 i, w857003 i⟩) hσ).symm⟩
  have hlift := fun (w : ℂ) => w232121 w
  choose w954871 w723805 w958665 w493069 w444947 using hlift
  let w391663 : (Fin n → ℂ) → (Fin n → ℂ) := fun y i => w954871 (y i)
  have w261566 : ∀ y, w211692.w289926 (w391663 y) = y := fun y => funext fun i => w444947 (y i)
  let w421579 : Finset (Fin n → ℂ) := Finset.univ.image (fun ι => w391663 (w626597 ι))
  have hinj : Function.Injective (fun ι : L →ₐ[K0] ℂ => w391663 (w626597 ι)) := by
    intro ι ι' h
    have h1 : w626597 ι = w626597 ι' := by
      have h2 := congrArg w211692.w289926 h
      simp only [w261566] at h2
      exact h2
    refine IntermediateField.algHom_ext_of_eq_adjoin (↥K0) w842274 ?_
    rintro _ ⟨i, rfl⟩
    exact congrFun h1 i
  have hcard : (w421579.card : ℝ) = Module.finrank K0 L := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, AlgHom.card]
  have w402172 : ∀ z ∈ w421579, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ 10 * X ^ 2) ∧
        w211692.w046545 (w754429 w413139) a w145145 g z := by
    intro z hz
    obtain ⟨ι, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨σ, hσ⟩ := w855606 ι
    have w549404 : ∀ i, w099071.w528275 (w403459 i) (w626597 ι (a i)) (w626597 ι i) := by
      intro i
      rw [hσ]
      exact ((w211692.Z.w197219.w877271 σ.toRingHom).1 _ _ _).2 (hrel i)
    have hg : ∀ i, ∃ g : Matrix (Fin 2) (Fin 2) ℤ, w099071.J.v785893 g ∧ g.det = (w403459 i : ℤ) ∧
        w099071.w626052 g (w391663 (w626597 ι) (a i)) (w391663 (w626597 ι) i) := by
      intro i
      have h1 : w099071.w528275 (w403459 i) (w099071.w478872 (w391663 (w626597 ι) (a i))) (w099071.w478872 (w391663 (w626597 ι) i)) := by
        rw [← w513606 (w723805 _), ← w513606 (w723805 _)]
        show w099071.w528275 (w403459 i) (w211692.w478872 (w954871 (w626597 ι (a i)))) (w211692.w478872 (w954871 (w626597 ι i)))
        rw [w444947, w444947]
        exact w549404 i
      exact w099071.J.w306484 (w403459 i) _ _ (w723805 _) (w723805 _) h1
    choose w015617 w220496 w003901 w998494 using hg
    have w296507 : ∀ i, ((w015617 i).map (Int.cast : ℤ → ℝ)).det = (w403459 i : ℝ) := by
      intro i
      have h := w003901 i
      rw [Matrix.det_fin_two] at h ⊢
      simp only [Matrix.map_apply]
      have h' : (((w015617 i 0 0 * w015617 i 1 1 - w015617 i 0 1 * w015617 i 1 0 : ℤ)) : ℝ) = ((w403459 i : ℤ) : ℝ) := by
        rw [h]
      push_cast at h'
      exact h'
    have heqR : ∀ i, ((((w015617 i).map (Int.cast : ℤ → ℝ)) 0 0 : ℝ) : ℂ) * w391663 (w626597 ι) (a i) +
        ((((w015617 i).map (Int.cast : ℤ → ℝ)) 0 1 : ℝ) : ℂ) =
        w391663 (w626597 ι) i * (((((w015617 i).map (Int.cast : ℤ → ℝ)) 1 0 : ℝ) : ℂ) * w391663 (w626597 ι) (a i) +
          ((((w015617 i).map (Int.cast : ℤ → ℝ)) 1 1 : ℝ) : ℂ)) := by
      intro i
      have h := (w998494 i).2
      simp only [Matrix.map_apply, Complex.ofReal_intCast]
      exact h
    refine ⟨fun i => (w015617 i).map (Int.cast : ℤ → ℝ), fun i r s => ⟨⟨w015617 i r s, rfl⟩, ?_⟩,
      ?_, fun i => ⟨w958665 _, w493069 _, w723805 _, ?_, heqR i, fun hi => ⟨w800729.2.1 i hi, ?_⟩⟩⟩
    · have hb := w376260 ((w015617 i).map (Int.cast : ℤ → ℝ)) (w391663 (w626597 ι) (a i)) (w391663 (w626597 ι) i)
        (fun r s => ⟨w015617 i r s, rfl⟩) (by rw [w296507]; exact_mod_cast (by
          have := (w998494 i).1; rw [w003901 i] at this; exact_mod_cast this))
        (w958665 _) (w413212 (w723805 _) (w958665 _) (w493069 _)) (w958665 _)
        (w413212 (w723805 _) (w958665 _) (w493069 _)) (heqR i) r s
      rw [w296507] at hb
      have w595136 : (0 : ℝ) ≤ w403459 i := Nat.cast_nonneg _
      have hsq : (w403459 i : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ w595136 (hNX i) 2
      linarith
    · exact w982449 w413139 _ (by
        rw [w261566, hσ]
        intro F hF
        rw [v938577, w391614 F hF, map_zero])
    · rw [w296507]
      have := (w998494 i).1
      rw [w003901 i] at this
      exact_mod_cast this
    · have hai := w800729.2.1 i hi
      have hM := w998494 i
      rw [hai] at hM
      have h2 : (2 : ℤ) ≤ (w015617 i).det := by rw [w003901 i]; exact_mod_cast w205478 i hi
      have := w874081 (w015617 i) (w391663 (w626597 ι) i) (w723805 _) (w220496 i) hM h2
      simp only [Matrix.map_apply]
      exact_mod_cast this
  have w857782 : (1 : ℝ) ≤ 10 * X ^ 2 := by nlinarith
  have hlt : w068218 * (10 * X ^ 2) ^ ε < (w421579.card : ℝ) := by rw [hcard]; exact hineq
  obtain ⟨p, hp, hacc⟩ := w755951 _ w857782 w421579 w402172 hlt
  obtain ⟨ι, -, hι⟩ := Finset.mem_image.1 hp
  obtain ⟨σ, hσ⟩ := w855606 ι
  refine ⟨σ, p, fun i => ?_, hacc, ?_⟩
  · rw [← hι]; exact w723805 _
  · rw [← hι, w261566, hσ]

theorem w656951 (M : ℝ) (κ : ℕ) (hκ : 1 ≤ κ) (hM : 0 ≤ M) :
    (10 * (M ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) ≤ 2 * Real.sqrt M := by
  have hκ' : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have w336326 : (κ : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have e1 : (10 * (M ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) =
      (10 : ℝ) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) * Real.sqrt M := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← pow_mul, ← Real.rpow_natCast M (κ * 2),
      ← Real.rpow_mul hM, Real.sqrt_eq_rpow,
      show ((κ * 2 : ℕ) : ℝ) * (1 / ((4 * κ : ℕ) : ℝ)) = 1 / 2 by push_cast; field_simp; ring]
  rw [e1]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  calc (10 : ℝ) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) ≤ 10 ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith))
    _ ≤ 16 ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    _ = 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)

theorem w087585 (A D c d : ℝ) (κ : ℕ) (hκ : 1 ≤ κ) (hA : 1 ≤ A) (hD : 1 ≤ D) (hc : 0 ≤ c)
    (hd : 8 * A * D * c ^ 2 < d) :
    c * (10 * ((2 * A * (D * d)) ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) < d := by
  have w376869 : 0 ≤ 8 * A * D * c ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (sq_nonneg c)
  have w579870 : 0 < d := lt_of_le_of_lt w376869 hd
  have hM : 0 ≤ 2 * A * (D * d) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (mul_nonneg (by linarith) w579870.le)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (w656951 _ κ hκ hM) hc) ?_
  have hs := Real.sq_sqrt hM
  have h2 : (c * (2 * Real.sqrt (2 * A * (D * d)))) ^ 2 < d ^ 2 := by
    have e : (c * (2 * Real.sqrt (2 * A * (D * d)))) ^ 2 = 4 * c ^ 2 * (2 * A * (D * d)) := by
      rw [mul_pow, mul_pow, hs]; ring
    rw [e]; nlinarith [mul_lt_mul_of_pos_right hd w579870]
  exact lt_of_pow_lt_pow_left₀ 2 w579870.le h2

theorem w960457 (w536589 : w160848.w558279) : v952115 := by
  intro A B ν n δ D r K x w413139 hH hFG hδ halg w217862 hrn w391614
  classical
  obtain ⟨w022064, t, K₀, ht, hfin, hrank, hK⟩ := hFG
  have w356766 : ∀ y : ℂ, y ∈ K → y ∈ K₀ := fun y hy => by
    rw [← hK] at hy; exact (IntermediateField.mem_restrictScalars ℚ).1 hy
  obtain ⟨⟨T, w145145, a⟩, w650951, w800729⟩ := w484238 x r w217862
  have w351038 : T.card ≤ r := w650951
  have hfd : FiniteDimensional K (IntermediateField.adjoin K (Set.range x)) :=
    IntermediateField.finiteDimensional_adjoin fun y hy => by
      obtain ⟨i, rfl⟩ := hy; exact (halg i).isIntegral
  have w110546 : 0 < Module.finrank K (IntermediateField.adjoin K (Set.range x)) := Module.finrank_pos
  have hD1 : 0 < D := lt_of_lt_of_le Module.finrank_pos hrank
  set d := Module.finrank K (IntermediateField.adjoin K (Set.range x)) with hd
  have w795580 : ∀ i, IsAlgebraic (w099071.C.w297251 t) (x i) ∧ (minpoly (w099071.C.w297251 t) (x i)).natDegree ≤ D * d := by
    intro i
    have hxi : x i ∈ IntermediateField.adjoin K (Set.range x) :=
      IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
    have hint : IsIntegral K (x i) := (halg i).isIntegral
    obtain ⟨h1, h2⟩ := w262600 K₀ (x i) ((minpoly K (x i)).map (algebraMap K ℂ))
      (Polynomial.map_ne_zero (minpoly.ne_zero hint))
      (fun j => by rw [Polynomial.coeff_map]; exact w356766 _ ((minpoly K (x i)).coeff j).2)
      (by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact minpoly.aeval K (x i))
    refine ⟨h1, h2.trans (Nat.mul_le_mul hrank ?_)⟩
    have e : minpoly K (x i) =
        minpoly K (⟨x i, hxi⟩ : IntermediateField.adjoin K (Set.range x)) :=
      minpoly.algebraMap_eq (algebraMap (IntermediateField.adjoin K (Set.range x)) ℂ).injective ⟨x i, hxi⟩
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K ℂ).injective, e]
    haveI : Module.Free K (IntermediateField.adjoin K (Set.range x)) := Module.Free.of_divisionRing _ _
    exact minpoly.natDegree_le _
  have hL := w536589 (A : ℝ) B (by exact_mod_cast hH.one) hH.abc w022064 t ht (D * d)
  have w831995 := w800729
  obtain ⟨w198483, w317988, -, hoff⟩ := w831995
  have hN : ∀ i, ∃ N : ℕ, w099071.w528275 N (x (a i)) (x i) ∧ (i ∈ w145145 → 2 ≤ N) ∧
      (N : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ w927159 B := by
    intro i
    by_cases hi : i ∈ w145145
    · have hai : a i = i := w317988 i hi
      obtain ⟨N, hN2, w285842, w194011⟩ := (hL.2 (x i) (w795580 i).1 (w795580 i).2 ((w198483 i).1 hi)).2
      exact ⟨N, by rw [hai]; exact w194011, fun _ => hN2, w285842⟩
    · obtain ⟨-, hac, N, w271105⟩ := hoff i hi
      have w641499 : ¬ w099071.w974330 (x (a i)) := fun h => hac ((w198483 (a i)).2 h)
      exact ⟨N, w271105, fun h => absurd h hi,
        hL.1 _ _ N (w795580 (a i)).1 (w795580 i).1 (w795580 (a i)).2 (w795580 i).2 w641499 w271105⟩
  choose w403459 w786931 w884177 w470058 using hN
  obtain ⟨i0, -, w802658⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), i ∉ T :=
    Finset.exists_mem_notMem_of_card_lt_card (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hH.one
  have w316677 : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have w578897 : 1 ≤ w927159 B := Nat.one_le_iff_ne_zero.2 (by unfold w160848.w927159; positivity)
  have w296089 : (1 : ℝ) ≤ ((D * d : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hM1 : (1 : ℝ) ≤ 2 * (A : ℝ) * ((D * d : ℕ) : ℝ) := by nlinarith
  by_cases w740289 : (d : ℝ) ≤ 8 * (A : ℝ) * (D : ℝ) * ((ν δ : ℕ) : ℝ) ^ 2
  · left
    refine ⟨a i0, i0, w403459 i0, ?_, w786931 i0, fun h => ?_⟩
    · have h1 : 2 * (A : ℝ) * ((D * d : ℕ) : ℝ) ≤ (((4 * A * D * ν δ : ℕ) : ℝ)) ^ 2 := by
        have := mul_le_mul_of_nonneg_left w740289
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith) : (0 : ℝ) ≤ 2 * A * D)
        push_cast; nlinarith [this]
      have h2 : (w403459 i0 : ℝ) ≤ (((4 * A * D * ν δ) ^ (2 * w927159 B) : ℕ) : ℝ) := by
        calc (w403459 i0 : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ w927159 B := w470058 i0
          _ ≤ ((((4 * A * D * ν δ : ℕ) : ℝ)) ^ 2) ^ w927159 B := pow_le_pow_left₀ (by linarith) h1 _
          _ = (((4 * A * D * ν δ) ^ (2 * w927159 B) : ℕ) : ℝ) := by rw [← pow_mul]; push_cast; ring
      exact_mod_cast h2
    · by_cases hi : i0 ∈ w145145
      · exact w884177 i0 hi
      · exact absurd (by rw [← h]; exact (hoff i0 hi).1) w802658
  · right
    push_neg at w740289
    have w633374 : ∀ G ∈ w754429 w413139, G.totalDegree ≤ δ := by
      intro G hG
      simp only [w211692.Z.w754429, Finset.mem_image] at hG
      obtain ⟨w400965, w736210, rfl⟩ := hG
      have h1 : (MvPolynomial.map (algebraMap K ℂ) w400965).totalDegree ≤ w400965.totalDegree := by
        simp only [MvPolynomial.totalDegree]
        exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
      exact h1.trans (w391614 w400965 w736210).1
    have w755951 : ∀ T' : ℝ, 1 ≤ T' → ∀ w421579 : Finset (Fin n → ℂ),
        (∀ z ∈ w421579, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
          (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
            w211692.w046545 (w754429 w413139) a w145145 g z) →
        (ν δ : ℝ) * T' ^ ((1 : ℝ) / ((4 * w927159 B : ℕ) : ℝ)) < (w421579.card : ℝ) →
          ∃ p ∈ w421579, v757291 (w754429 w413139) a w145145 p :=
      fun T' hT' w421579 w935674 hlt => hH.w857491 n le_rfl δ (w754429 w413139) a w145145 T' w421579 w633374 hT' w935674 hlt
    have hX : (1 : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ w927159 B := one_le_pow₀ hM1
    have hineq : (ν δ : ℝ) * (10 * ((2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ w927159 B) ^ 2) ^
        ((1 : ℝ) / ((4 * w927159 B : ℕ) : ℝ)) < (d : ℝ) := by
      have := w087585 (A : ℝ) (D : ℝ) (ν δ : ℝ) (d : ℝ) (w927159 B) w578897 hA1 w316677 (Nat.cast_nonneg _) w740289
      rw [Nat.cast_mul]; exact this
    obtain ⟨σ, p, w866758, hacc, w070888⟩ := w597489 K w413139 T w145145 a _ _ w755951 x hfd w800729
      (fun F hF => (w391614 F hF).2) w403459 _ hX w786931 w884177 w470058 hineq
    exact ⟨σ, T, w145145, a, p, w351038, w800729, w866758, hacc, w070888⟩

end

end w510821.w860629

namespace w510821

theorem w363560 : w160848.w092627 → w160848.w558279 → v952115 := fun _ h => w510821.w860629.w960457 h

end w510821
