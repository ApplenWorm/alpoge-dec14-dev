module
public import P.M15260
public import P.M99787
public import P.M30933
public import P.M65979
public import P.M45196
public import P.M33373
public import P.M39508
public import P.M54002
public import P.M50559

@[expose] public section

namespace w000636

open NumberField IsDedekindDomain Module Polynomial w351061 w387988 IntermediateField

private noncomputable def w079681 (d n : ℕ) : ℝ :=
  2 * d * n ^ 4 * ((d * n ^ 3 + 1) * (n + 2) + 1)

private theorem w507314 (d n : ℕ) : 0 ≤ w079681 d n := by
  unfold w079681
  positivity

private theorem w441119 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

private theorem w488321 {F K Ω : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Field Ω] [Algebra F Ω] (φ : F →+* K) (ι : K →+* Ω) (hι : ι.comp φ = algebraMap F Ω)
    {f : F[X]} (hf : f ≠ 0) {n : ℕ} (w044520 : f.natDegree ≤ n) {x : K} (hx : aeval (ι x) f = 0) :
    ht x ≤ (n + 2) * (1 + w155489 f) := by
  let : Algebra F K := φ.toAlgebra
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hxf : aeval x f = 0 := by
    apply ι.injective
    rw [map_zero, aeval_def, hom_eval₂, RingHom.algebraMap_toAlgebra, hι, ← aeval_def, hx]
  have hxg : aeval x (f * C f.leadingCoeff⁻¹) = 0 := by
    rw [map_mul, hxf, zero_mul]
  have h1 := w887298 (monic_mul_leadingCoeff_inv hf) hxg
  have w201631 : ∀ i, 0 ≤ ht (f.coeff i) := fun i => w552000 _
  have hS0 : 0 ≤ w155489 f := Finset.sum_nonneg fun i _ => w201631 i
  have hlead : ht f.leadingCoeff ≤ w155489 f :=
    Finset.single_le_sum (fun i _ => w201631 i) (Finset.self_mem_range_succ _)
  have h2 : w155489 (f * C f.leadingCoeff⁻¹) ≤
      w155489 f + (f.natDegree + 1) * ht f.leadingCoeff := by
    unfold w155489
    rw [natDegree_mul_C (inv_ne_zero hlc)]
    calc ∑ i ∈ Finset.range (f.natDegree + 1), ht ((f * C f.leadingCoeff⁻¹).coeff i)
        ≤ ∑ i ∈ Finset.range (f.natDegree + 1), (ht (f.coeff i) + ht f.leadingCoeff) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [coeff_mul_C]
          calc ht (f.coeff i * f.leadingCoeff⁻¹) ≤ ht (f.coeff i) + ht f.leadingCoeff⁻¹ :=
                w748277 _ _
            _ = ht (f.coeff i) + ht f.leadingCoeff := by rw [w212495]
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have w795580 : (f.natDegree : ℝ) + 1 ≤ n + 1 := by
    have : (f.natDegree : ℝ) ≤ n := by exact_mod_cast w044520
    linarith
  have w308160 : 0 ≤ ht f.leadingCoeff := w552000 _
  have h3 : (f.natDegree + 1 : ℝ) * ht f.leadingCoeff ≤ (n + 1) * w155489 f :=
    mul_le_mul w795580 hlead w308160 (by positivity)
  have w463900 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have w143865 : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

private theorem w157698 {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    {α : Ω} (hα : IsIntegral K α) : NumberField K⟮α⟯ := by
  have : FiniteDimensional K K⟮α⟯ := adjoin.finiteDimensional hα
  have : CharZero K⟮α⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮α⟯).injective
  have : FiniteDimensional ℚ K⟮α⟯ := Module.Finite.trans K K⟮α⟯
  exact ⟨⟩

private theorem v060362 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (α : Ω) :
    adjoin K ({AdjoinSimple.gen K α} : Set K⟮α⟯) = ⊤ := by
  apply lift_injective
  rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen]

private theorem w083131 (hD : w926456) {K Ω : Type} [Field K] [NumberField K] [Field Ω]
    [Algebra K Ω] {d n : ℕ} {S : ℝ} (hS : 0 ≤ S) {g : K[X]} (hg : g ≠ 0) (hgn : g.natDegree ≤ n)
    {α : Ω} (hα : aeval α g = 0) [NumberField K⟮α⟯] (w041014 : finrank ℚ K ≤ d * n ^ 2)
    (w774704 : ht (AdjoinSimple.gen K α) ≤ (n + 2) * (1 + S)) :
    finrank K K⟮α⟯ ≤ n ∧
      Real.log |(discr K⟮α⟯ : ℝ)| ≤ n * Real.log |(discr K : ℝ)| + w079681 d n * (1 + S) := by
  have hint : IsIntegral K α := (show IsAlgebraic K α from ⟨g, hg, hα⟩).isIntegral
  have hm : finrank K K⟮α⟯ ≤ n := by
    rw [adjoin.finrank hint]
    exact (natDegree_le_of_dvd (minpoly.dvd K α hα) hg).trans hgn
  refine ⟨hm, ?_⟩
  have h := hD K K⟮α⟯ (AdjoinSimple.gen K α) (v060362 α)
  have hD0 := w441119 K
  have w767044 : 0 ≤ ht (AdjoinSimple.gen K α) := w552000 _
  have w944736 : (finrank K K⟮α⟯ : ℝ) ≤ n := by exact_mod_cast hm
  have hdR : (finrank ℚ K : ℝ) ≤ d * n ^ 2 := by exact_mod_cast w041014
  have w143865 : (0 : ℝ) ≤ n := n.cast_nonneg
  have w579870 : (0 : ℝ) ≤ d := d.cast_nonneg
  have h1 : (1 : ℝ) ≤ 1 + S := by linarith
  have key : (d * n ^ 2 * n + 1) * ((n + 2) * (1 + S)) + 1 ≤
      ((d * n ^ 3 + 1) * ((n : ℝ) + 2) + 1) * (1 + S) := by
    have e : (d * (n : ℝ) ^ 2 * n + 1) * ((n + 2) * (1 + S)) =
        (d * n ^ 3 + 1) * ((n : ℝ) + 2) * (1 + S) := by ring
    rw [e]
    nlinarith
  calc Real.log |(discr K⟮α⟯ : ℝ)|
      ≤ finrank K K⟮α⟯ * Real.log |(discr K : ℝ)| +
          2 * finrank ℚ K * (finrank K K⟮α⟯ : ℝ) ^ 2 *
            ((finrank ℚ K * finrank K K⟮α⟯ + 1) * ht (AdjoinSimple.gen K α) + 1) := h
    _ ≤ n * Real.log |(discr K : ℝ)| +
          2 * (d * n ^ 2) * (n : ℝ) ^ 2 * ((d * n ^ 2 * n + 1) * ((n + 2) * (1 + S)) + 1) := by
        gcongr
    _ ≤ n * Real.log |(discr K : ℝ)| +
          2 * (d * n ^ 2) * (n : ℝ) ^ 2 * (((d * n ^ 3 + 1) * ((n : ℝ) + 2) + 1) * (1 + S)) := by
        gcongr
    _ = n * Real.log |(discr K : ℝ)| + w079681 d n * (1 + S) := by
        unfold w079681
        ring

private theorem w877660 (hD : w926456) (d n : ℕ) : ∃ C : ℝ,
    C = (n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * w079681 d n + (n + 2) ∧ 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.natDegree ≤ n → 3 ≤ w081043 (AlgebraicClosure F) n f →
      (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (p q : Fin 3 → L),
      finrank ℚ L ≤ d * n ^ 3 ∧
      Real.log |(discr L : ℝ)| ≤ C * (1 + w155489 f + Real.log |(discr F : ℝ)|) ∧
      (∀ i, ht (p i) + ht (q i) ≤ C * (1 + w155489 f)) ∧
      (∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0) ∧
      (∀ i, (q i = 1 ∧ (f.map (algebraMap F L)).IsRoot (p i)) ∨
        (p i = 1 ∧ q i = 0 ∧ f.natDegree < n)) := by
  classical
  refine ⟨(n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * w079681 d n + (n + 2), rfl,
    add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (w507314 d n)))
      (by positivity), ?_⟩
  intro F _ _ hd f w044520 w725415 _
  have hf : f ≠ 0 := by
    rintro rfl
    unfold w081043 at w725415
    rw [rootSet_zero, Set.ncard_empty, natDegree_zero] at w725415
    split_ifs at w725415 <;> omega
  have hS : 0 ≤ w155489 f := Finset.sum_nonneg fun i _ => w552000 _
  obtain ⟨a, ha, P, Q, hPQ, hdist⟩ : ∃ a : Fin 3 → AlgebraicClosure F, (∀ i, aeval (a i) f = 0) ∧
      ∃ P Q : Fin 3 → AlgebraicClosure F,
        (∀ i, (Q i = 1 ∧ P i = a i) ∨ (P i = 1 ∧ Q i = 0 ∧ f.natDegree < n)) ∧
        ∀ i j, i ≠ j → P i * Q j - P j * Q i ≠ 0 := by
    have hfin : (f.rootSet (AlgebraicClosure F)).Finite := rootSet_finite f _
    have hmem : ∀ x ∈ f.rootSet (AlgebraicClosure F), aeval x f = 0 :=
      fun x hx => (mem_rootSet.1 hx).2
    unfold w081043 at w725415
    by_cases h3 : 2 < (f.rootSet (AlgebraicClosure F)).ncard
    · obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := (Set.two_lt_ncard_iff hfin).1 h3
      refine ⟨![x, y, z], ?_, ![x, y, z], fun _ => 1, fun i => Or.inl ⟨rfl, rfl⟩, ?_⟩
      · intro i
        fin_cases i <;> simp [hmem x hx, hmem y hy, hmem z hz]
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp_all [sub_eq_zero, hxy.symm, hxz.symm, hyz.symm]
    · have hlt : f.natDegree < n := by
        by_contra h
        simp only [h, ↓reduceIte, add_zero] at w725415
        omega
      have h2 : 1 < (f.rootSet (AlgebraicClosure F)).ncard := by
        simp only [hlt, ↓reduceIte] at w725415
        omega
      obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff hfin).1 h2
      refine ⟨![x, y, x], ?_, ![x, y, 1], ![1, 1, 0], ?_, ?_⟩
      · intro i
        fin_cases i <;> simp [hmem x hx, hmem y hy]
      · intro i
        fin_cases i <;> simp [hlt]
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [sub_eq_zero, hxy.symm]
  have hn : 1 ≤ n := (natDegree_pos_of_aeval_root hf (ha 0)
    (fun x hx => (algebraMap F (AlgebraicClosure F)).injective (by rw [hx, map_zero]))).trans_le w044520
  have hint : ∀ i, IsIntegral F (a i) :=
    fun i => (show IsAlgebraic F (a i) from ⟨f, hf, ha i⟩).isIntegral
  have hdn : ∀ k : ℕ, k ≤ 2 → d * n ^ k ≤ d * n ^ 2 := fun k hk =>
    Nat.mul_le_mul_left d (Nat.pow_le_pow_right hn hk)
  set K₁ : IntermediateField F (AlgebraicClosure F) := F⟮a 0⟯
  have : NumberField K₁ := w157698 (hint 0)
  set g₁ : K₁[X] := f.map (algebraMap F K₁) with hg₁
  have w501104 : g₁ ≠ 0 := Polynomial.map_ne_zero hf
  have w562776 : g₁.natDegree ≤ n := by rw [hg₁, natDegree_map]; exact w044520
  have w343483 : ∀ i, aeval (a i) g₁ = 0 := fun i => by rw [hg₁, aeval_map_algebraMap]; exact ha i
  set K₂ : IntermediateField K₁ (AlgebraicClosure F) := adjoin K₁ {a 1}
  have : NumberField K₂ := w157698 (IsIntegral.tower_top (A := K₁) (hint 1))
  set g₂ : K₂[X] := g₁.map (algebraMap K₁ K₂) with hg₂
  have w157352 : g₂ ≠ 0 := Polynomial.map_ne_zero w501104
  have w562580 : g₂.natDegree ≤ n := by rw [hg₂, natDegree_map]; exact w562776
  have w577509 : ∀ i, aeval (a i) g₂ = 0 := fun i => by rw [hg₂, aeval_map_algebraMap]; exact w343483 i
  set K₃ : IntermediateField K₂ (AlgebraicClosure F) := adjoin K₂ {a 2}
  have : NumberField K₃ :=
    w157698 (IsIntegral.tower_top (A := K₂) (IsIntegral.tower_top (A := K₁) (hint 2)))
  let φ₁ : F →+* K₁ := algebraMap F K₁
  let φ₂ : F →+* K₂ := (algebraMap K₁ K₂).comp φ₁
  let φ₃ : F →+* K₃ := (algebraMap K₂ K₃).comp φ₂
  have hφ₁ : (algebraMap K₁ (AlgebraicClosure F)).comp φ₁ = algebraMap F (AlgebraicClosure F) :=
    RingHom.ext fun _ => rfl
  have hφ₂ : (algebraMap K₂ (AlgebraicClosure F)).comp φ₂ = algebraMap F (AlgebraicClosure F) :=
    RingHom.ext fun _ => rfl
  have w361088 : (algebraMap K₃ (AlgebraicClosure F)).comp φ₃ = algebraMap F (AlgebraicClosure F) :=
    RingHom.ext fun _ => rfl
  have w774704 : ∀ {K : Type} [Field K] [NumberField K] (φ : F →+* K) (ι : K →+* AlgebraicClosure F),
      ι.comp φ = algebraMap F (AlgebraicClosure F) → ∀ x : K, (∃ i, ι x = a i) →
        ht x ≤ (n + 2) * (1 + w155489 f) := by
    rintro K _ _ φ ι hι x ⟨i, hx⟩
    exact w488321 φ ι hι hf w044520 (by rw [hx]; exact ha i)
  obtain ⟨hm₁, w731726⟩ := w083131 (d := d) hD hS hf w044520 (ha 0) (by rw [hd]; simpa using hdn 0 (by norm_num))
    (w774704 φ₁ _ hφ₁ _ ⟨0, AdjoinSimple.algebraMap_gen F (a 0)⟩)
  have hd₁ : finrank ℚ K₁ ≤ d * n := by
    rw [← Module.finrank_mul_finrank ℚ F K₁, hd]
    exact Nat.mul_le_mul_left d hm₁
  obtain ⟨hm₂, w027689⟩ := w083131 (d := d) hD hS w501104 w562776 (w343483 1)
    (hd₁.trans (by simpa using hdn 1 (by norm_num)))
    (w774704 φ₂ _ hφ₂ _ ⟨1, AdjoinSimple.algebraMap_gen K₁ (a 1)⟩)
  have hd₂ : finrank ℚ K₂ ≤ d * n ^ 2 := by
    have : Module.Free K₁ K₂ := Module.Free.of_divisionRing K₁ K₂
    rw [← Module.finrank_mul_finrank ℚ K₁ K₂, pow_two, ← mul_assoc]
    exact Nat.mul_le_mul hd₁ hm₂
  obtain ⟨w881370, w049386⟩ := w083131 (d := d) hD hS w157352 w562580 (w577509 2) hd₂
    (w774704 φ₃ _ w361088 _ ⟨2, AdjoinSimple.algebraMap_gen K₂ (a 2)⟩)
  have hd₃ : finrank ℚ K₃ ≤ d * n ^ 3 := by
    have : Module.Free K₂ K₃ := Module.Free.of_divisionRing K₂ K₃
    rw [← Module.finrank_mul_finrank ℚ K₂ K₃, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul hd₂ w881370
  have hmem : ∀ i, a i ∈ K₃ := by
    intro i
    fin_cases i
    · exact K₃.algebraMap_mem ⟨a 0, K₂.algebraMap_mem ⟨a 0, mem_adjoin_simple_self F (a 0)⟩⟩
    · exact K₃.algebraMap_mem ⟨a 1, mem_adjoin_simple_self K₁ (a 1)⟩
    · exact mem_adjoin_simple_self K₂ (a 2)
  have w224487 : ∀ i, P i ∈ K₃ := fun i => by
    rcases hPQ i with ⟨-, h⟩ | ⟨h, -, -⟩ <;> rw [h]
    · exact hmem i
    · exact K₃.one_mem
  have w996371 : ∀ i, Q i ∈ K₃ := fun i => by
    rcases hPQ i with ⟨h, -⟩ | ⟨-, h, -⟩ <;> rw [h]
    · exact K₃.one_mem
    · exact K₃.zero_mem
  have hE := w507314 d n
  have w143865 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hC : (n : ℝ) + 2 ≤ (n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * w079681 d n + (n + 2) := by
    have : 0 ≤ ((n : ℝ) ^ 2 + n + 1) * w079681 d n := mul_nonneg (by positivity) hE
    nlinarith [pow_nonneg w143865 3]
  refine ⟨K₃, inferInstance, inferInstance, φ₃.toAlgebra, fun i => ⟨P i, w224487 i⟩,
    fun i => ⟨Q i, w996371 i⟩, hd₃, ?_, ?_, ?_, ?_⟩
  · have h0 := w441119 F
    have e₂ := w027689.trans (add_le_add (mul_le_mul_of_nonneg_left w731726 w143865) le_rfl)
    have e₃ := w049386.trans (add_le_add (mul_le_mul_of_nonneg_left e₂ w143865) le_rfl)
    refine e₃.trans (le_of_sub_nonneg ?_)
    have key : ((n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * w079681 d n + (n + 2)) *
          (1 + w155489 f + Real.log |(discr F : ℝ)|) -
        (n * (n * (n * Real.log |(discr F : ℝ)| + w079681 d n * (1 + w155489 f)) +
          w079681 d n * (1 + w155489 f)) + w079681 d n * (1 + w155489 f)) =
        (n : ℝ) ^ 3 * (1 + w155489 f) +
          ((n : ℝ) ^ 2 + n + 1) * w079681 d n * Real.log |(discr F : ℝ)| +
          (n + 2) * (1 + w155489 f + Real.log |(discr F : ℝ)|) := by
      ring
    rw [key]
    positivity
  · intro i
    dsimp only
    have hC' : ((n : ℝ) + 2) * (1 + w155489 f) ≤
        ((n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * w079681 d n + (n + 2)) * (1 + w155489 f) :=
      mul_le_mul_of_nonneg_right hC (by linarith)
    rcases hPQ i with ⟨hQ, hP⟩ | ⟨hP, hQ, -⟩
    · have hq : (⟨Q i, w996371 i⟩ : K₃) = 1 := Subtype.ext hQ
      rw [hq, w658758, add_zero]
      exact (w774704 φ₃ _ w361088 _ ⟨i, hP⟩).trans hC'
    · have hp : (⟨P i, w224487 i⟩ : K₃) = 1 := Subtype.ext hP
      have hq : (⟨Q i, w996371 i⟩ : K₃) = 0 := Subtype.ext hQ
      rw [hp, hq, w658758, w158926, add_zero]
      exact (mul_nonneg (by linarith) (by linarith)).trans hC'
  · intro i j hij h
    apply hdist i j hij
    simpa using congrArg Subtype.val h
  · intro i
    dsimp only
    rcases hPQ i with ⟨hQ, hP⟩ | ⟨hP, hQ, hlt⟩
    · refine Or.inl ⟨Subtype.ext hQ, ?_⟩
      rw [IsRoot.def]
      apply (algebraMap K₃ (AlgebraicClosure F)).injective
      rw [map_zero, eval_map, hom_eval₂, RingHom.algebraMap_toAlgebra, w361088, ← aeval_def]
      change aeval (P i) f = 0
      rw [hP]
      exact ha i
    · exact Or.inr ⟨Subtype.ext hP, Subtype.ext hQ, hlt⟩

def w463161 (d n : ℕ) : ℕ :=
  n ^ 3 + (n ^ 2 + n + 1) * (2 * d * n ^ 4 * ((d * n ^ 3 + 1) * (n + 2) + 1)) + (n + 2)

theorem w078460 (d n : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (f : F[X]) (w044520 : f.natDegree ≤ n)
    (hroots : 3 ≤ w081043 (AlgebraicClosure F) n f) (w639332 : ∀ i, IsIntegral ℤ (f.coeff i)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (p q : Fin 3 → L),
      finrank ℚ L ≤ d * n ^ 3 ∧
      Real.log |(discr L : ℝ)| ≤
        w463161 d n * (1 + w155489 f + Real.log |(discr F : ℝ)|) ∧
      (∀ i, ht (p i) + ht (q i) ≤ w463161 d n * (1 + w155489 f)) ∧
      (∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0) ∧
      (∀ i, (q i = 1 ∧ (f.map (algebraMap F L)).IsRoot (p i)) ∨
        (p i = 1 ∧ q i = 0 ∧ f.natDegree < n)) := by
  obtain ⟨C, hCe, -, hC⟩ := w877660 w887091 d n
  have e : (w463161 d n : ℝ) = C := by
    rw [hCe, w463161, w079681]
    push_cast
    ring
  rw [e]
  exact hC F hd f w044520 hroots w639332

private theorem w696981 {γ : WithZero (Multiplicative ℤ)} (h : γ < 1) : γ ≤ WithZero.exp (-1) := by
  rcases eq_or_ne γ 0 with rfl | h0
  · exact zero_le
  · rw [← WithZero.exp_log h0] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]
    omega

private theorem w675747 {L : Type} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) (n : ℕ) {g : L[X]} (hg : ∀ i, v.valuation L (g.coeff i) ≤ 1)
    {x z : L} (hx : v.valuation L x ≤ 1) (hz : v.valuation L z ≤ 1) :
    v.valuation L (w009707 n g x z) ≤ 1 := by
  unfold w009707
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow]
  exact mul_le_one' (mul_le_one' (hg i) (pow_le_one' hx _)) (pow_le_one' hz _)

open Classical in
theorem w723072 {L : Type} [Field L] [NumberField L] {ε A : ℝ}
    (hA : ∀ y : L, y ≠ 0 → y ≠ 1 →
      ht y ≤ (1 + ε) * w647290 y + A * (1 + Real.log |(discr L : ℝ)|))
    (hε : 0 ≤ ε) {n : ℕ} {g : L[X]} (hg : g.natDegree ≤ n)
    (w639332 : ∀ i, IsIntegral ℤ (g.coeff i)) (p q : Fin 3 → L)
    (hD : ∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0)
    (w167635 : ∀ i, (q i = 1 ∧ g.IsRoot (p i)) ∨ (p i = 1 ∧ q i = 0 ∧ g.natDegree < n))
    (S : Finset (HeightOneSpectrum (𝓞 L))) (μ w x z : L) (hμ : μ ≠ 0) (hw : w514986 S w)
    (hz : z ≠ 0) (hx : w894528 S x) (w055033 : w894528 S z)
    (hF : w009707 n g x z = μ * w) :
    ht (x / z) ≤ (1 + ε) * (w698540 S + ht μ) +
      (1 + ε) * (8 * ∑ i, (ht (p i) + ht (q i)) + 6) +
      A * (1 + Real.log |(discr L : ℝ)|) + 5 * ∑ i, (ht (p i) + ht (q i)) + 5 := by
  obtain ⟨D, w134855⟩ : ∃ D : Fin 3 → Fin 3 → L, D = fun i j => p i * q j - p j * q i := ⟨_, rfl⟩
  obtain ⟨ℓ, w832117⟩ : ∃ ℓ : Fin 3 → L, ℓ = fun i => q i * x - p i * z := ⟨_, rfl⟩
  have w564942 : ∀ i j, i ≠ j → D i j ≠ 0 := fun i j h => by simpa [w134855] using hD i j h
  have w281603 : w ≠ 0 := hw.1
  have w404672 : ∀ i, ℓ i ≠ 0 := by
    intro i
    rcases w167635 i with ⟨hq, hr⟩ | ⟨hp, hq, -⟩
    · intro h0
      have hxz : x / z = p i := by
        have : x = p i * z := by simpa [w832117, hq, sub_eq_zero] using h0
        rw [this, mul_div_cancel_right₀ _ hz]
      have := w051644 hg x hz
      rw [hxz, hr.eq_zero, mul_zero, hF] at this
      exact mul_ne_zero hμ w281603 this
    · simpa [w832117, hp, hq] using hz
  set w538558 := (w241348 μ).filter (· ∉ S) with hTμ
  set B := w241348 (p 0) ∪ w241348 (p 1) ∪ w241348 (p 2) ∪
    w241348 (D 1 2) ∪ w241348 (D 2 0) ∪ w241348 (D 0 1) with hB
  set T := S ∪ w538558 ∪ B with hT
  have hint : ∀ (v : HeightOneSpectrum (𝓞 L)) i, v.valuation L (g.coeff i) ≤ 1 :=
    fun v i => w398225 v (w639332 i)
  have hunit : ∀ {y : L} (v : HeightOneSpectrum (𝓞 L)), y ≠ 0 → v ∉ w241348 y →
      v.valuation L y = 1 := fun {y} v hy w573381 => by
    by_contra h
    exact w573381 ((w172054 hy).2 h)
  have hle : ∀ {y : L} (v : HeightOneSpectrum (𝓞 L)), v ∉ w241348 y →
      v.valuation L y ≤ 1 := fun {y} v w573381 => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · exact (hunit v hy w573381).le
  have w127989 : ∀ v ∉ T, ∀ i, v.valuation L (ℓ i) = 1 := by
    intro v w573381 i
    have w651042 : v ∉ S := fun h => w573381 (by simp [hT, h])
    have w995993 : v ∉ w538558 := fun h => w573381 (by simp [hT, h])
    have hp0 : v ∉ w241348 (p 0) := fun h => w573381 (by simp [hT, hB, h])
    have hp1 : v ∉ w241348 (p 1) := fun h => w573381 (by simp [hT, hB, h])
    have hp2 : v ∉ w241348 (p 2) := fun h => w573381 (by simp [hT, hB, h])
    have w624881 : v.valuation L μ = 1 := by
      refine hunit v hμ fun h => w995993 ?_
      simp [hTμ, h, w651042]
    have w599514 : v.valuation L (w009707 n g x z) = 1 := by
      rw [hF, map_mul, w624881, hw.2 v w651042, one_mul]
    have w710571 : ∀ j, v.valuation L (p j) ≤ 1 := by
      intro j
      fin_cases j
      · exact hle v hp0
      · exact hle v hp1
      · exact hle v hp2
    rcases w167635 i with ⟨hq, hr⟩ | ⟨hp, hq, hlt⟩
    · simpa [w832117, hq] using
        w810547 v hg (hint v) hr (w710571 i) (hx v w651042) (w055033 v w651042) w599514
    · simpa [w832117, hp, hq] using
        w075592 v hlt (hint v) (hx v w651042) (w055033 v w651042) w599514
  have w675665 : ∀ v ∉ T, v.valuation L (D 1 2) = 1 ∧ v.valuation L (D 2 0) = 1 ∧
      v.valuation L (D 0 1) = 1 := by
    intro v w573381
    have h12 : v ∉ w241348 (D 1 2) := fun h => w573381 (by simp [hT, hB, h])
    have w739633 : v ∉ w241348 (D 2 0) := fun h => w573381 (by simp [hT, hB, h])
    have w254759 : v ∉ w241348 (D 0 1) := fun h => w573381 (by simp [hT, hB, h])
    exact ⟨hunit v (w564942 1 2 (by decide)) h12, hunit v (w564942 2 0 (by decide)) w739633,
      hunit v (w564942 0 1 (by decide)) w254759⟩
  have hN : -(D 1 2 * ℓ 0) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (w564942 1 2 (by decide)) (w404672 0))
  have w547519 : D 2 0 * ℓ 1 ≠ 0 := mul_ne_zero (w564942 2 0 (by decide)) (w404672 1)
  have hdiff : -(D 1 2 * ℓ 0) - D 2 0 * ℓ 1 = D 0 1 * ℓ 2 := by
    simp only [w134855, w832117]
    ring
  have w362347 : -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) ≠ 0 := div_ne_zero hN w547519
  have w204769 : -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq w547519]
    intro h
    rw [h, sub_self] at hdiff
    exact mul_ne_zero (w564942 0 1 (by decide)) (w404672 2) hdiff.symm
  have w795431 : -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) - 1 = D 0 1 * ℓ 2 / (D 2 0 * ℓ 1) := by
    rw [div_sub_one w547519, hdiff]
  have w239852 : w647290 (-(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1)) ≤ w698540 T := by
    refine w595074 T fun v w573381 => ⟨?_, ?_⟩
    · rw [map_div₀, Valuation.map_neg, map_mul, map_mul, (w675665 v w573381).1, (w675665 v w573381).2.1,
        w127989 v w573381 0, w127989 v w573381 1]
      simp
    · rw [w795431, map_div₀, map_mul, map_mul, (w675665 v w573381).2.1, (w675665 v w573381).2.2, w127989 v w573381 1,
        w127989 v w573381 2]
      simp
  have w069881 : w698540 w538558 ≤ ht μ := by
    have h := w005070 hμ w538558 1 fun v w573381 => by
      rw [hTμ, Finset.mem_filter] at w573381
      have w713276 : v.valuation L μ ≠ 1 := (w172054 hμ).1 w573381.1
      have w444788 := w675747 v n (hint v) (hx v w573381.2) (w055033 v w573381.2)
      rw [hF, map_mul, hw.2 v w573381.2, mul_one] at w444788
      simpa using w696981 (lt_of_le_of_ne w444788 w713276)
    simpa using h
  have w896707 : w698540 B ≤ 2 * (ht (p 0) + ht (p 1) + ht (p 2) + ht (D 1 2) + ht (D 2 0) +
      ht (D 0 1)) := by
    have u1 := w079263 (w241348 (p 0) ∪ w241348 (p 1) ∪ w241348 (p 2) ∪
      w241348 (D 1 2) ∪ w241348 (D 2 0)) (w241348 (D 0 1))
    have w780697 := w079263 (w241348 (p 0) ∪ w241348 (p 1) ∪ w241348 (p 2) ∪
      w241348 (D 1 2)) (w241348 (D 2 0))
    have w991243 := w079263 (w241348 (p 0) ∪ w241348 (p 1) ∪
      w241348 (p 2)) (w241348 (D 1 2))
    have u4 := w079263 (w241348 (p 0) ∪ w241348 (p 1)) (w241348 (p 2))
    have w801816 := w079263 (w241348 (p 0)) (w241348 (p 1))
    have s0 := w790976 (p 0)
    have s1 := w790976 (p 1)
    have s2 := w790976 (p 2)
    have w624511 := w790976 (D 1 2)
    have w886459 := w790976 (D 2 0)
    have w407511 := w790976 (D 0 1)
    rw [hB]
    linarith
  have w438916 : w698540 T ≤ w698540 S + ht μ + w698540 B := by
    have u1 := w079263 (S ∪ w538558) B
    have w780697 := w079263 S w538558
    rw [hT]
    linarith
  have w706330 : ∀ i j, ht (D i j) ≤ ht (p i) + ht (q j) + ht (p j) + ht (q i) + Real.log 2 := by
    intro i j
    have h1 := w727055 (p i * q j) (p j * q i)
    have h2 := w748277 (p i) (q j)
    have h3 := w748277 (p j) (q i)
    rw [w134855]
    linarith
  have w667311 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have w437485 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w557112 : -(D 1 2 * q 0) * -(D 2 0 * p 1) - D 1 2 * p 0 * (D 2 0 * q 1) ≠ 0 := by
    have h : -(D 1 2 * q 0) * -(D 2 0 * p 1) - D 1 2 * p 0 * (D 2 0 * q 1) =
        D 1 2 * D 2 0 * D 1 0 := by
      simp only [w134855]
      ring
    rw [h]
    exact mul_ne_zero (mul_ne_zero (w564942 1 2 (by decide)) (w564942 2 0 (by decide)))
      (w564942 1 0 (by decide))
  have w114136 := w687038 (-(D 1 2 * q 0)) (D 1 2 * p 0) (D 2 0 * q 1)
    (-(D 2 0 * p 1)) x z w557112
  have w568777 : (-(D 1 2 * q 0) * x + D 1 2 * p 0 * z) / (D 2 0 * q 1 * x + -(D 2 0 * p 1) * z) =
      -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) := by
    congr 1 <;> (simp only [w832117]; ring)
  rw [w568777, w120988, w120988] at w114136
  have m1 := w748277 (D 1 2) (q 0)
  have w066881 := w748277 (D 1 2) (p 0)
  have w894543 := w748277 (D 2 0) (q 1)
  have w258653 := w748277 (D 2 0) (p 1)
  have habc := hA _ w362347 w204769
  have w714907 := w706330 1 2
  have w068713 := w706330 2 0
  have w675595 := w706330 0 1
  have hp0 := w552000 (p 0)
  have hp1 := w552000 (p 1)
  have hp2 := w552000 (p 2)
  have w190203 := w552000 (q 0)
  have w094685 := w552000 (q 1)
  have w423175 := w552000 (q 2)
  simp only [Fin.sum_univ_three]
  have w619423 : w647290 (-(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1)) ≤ w698540 S + ht μ +
      (8 * (ht (p 0) + ht (q 0) + (ht (p 1) + ht (q 1)) + (ht (p 2) + ht (q 2))) + 6) := by
    linarith
  have := mul_le_mul_of_nonneg_left w619423 (by linarith : (0 : ℝ) ≤ 1 + ε)
  nlinarith

end w000636
