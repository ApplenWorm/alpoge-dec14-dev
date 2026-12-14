import P.M93602
import P.M43443
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w985791.w524132.w441089
open w901613 MvPolynomial Module w955610 w985791.w524132
noncomputable section
variable {κ K : Type} [Field κ] [CharZero κ] [Field K] [Algebra κ K] {ν : ℕ} {y : Fin ν → K} {D : Fin ν → Derivation κ K K}

theorem w546005 {ι : Type} (M : ι → K) (D' : ι → Derivation κ K K) (s : Finset ι) (g : K) :
    (∑ c ∈ s, M c • D' c) g = ∑ c ∈ s, M c * D' c g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    rw [Finset.sum_insert hc, Finset.sum_insert hc, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]

theorem w220018 (hy : IsTranscendenceBasis κ y) (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) {u : Fin ν → K}
    (hu : v511422 D u ≠ 0) : ∃ D' : Fin ν → Derivation κ K K, (∀ a b, D' a (u b) = if a = b then 1 else 0) ∧ w469112 D' ∧
      ∀ u', v511422 D u' = v511422 D u * v511422 D' u' := by
  classical
  set M : Matrix (Fin ν) (Fin ν) K := Matrix.of fun a b => D a (u b) with hM
  have w557112 : IsUnit M.det := isUnit_iff_ne_zero.mpr hu
  set Q := M⁻¹ with hQ
  have w187120 : Q * M = 1 := Matrix.nonsing_inv_mul M w557112
  have w083861 : M * Q = 1 := Matrix.mul_nonsing_inv M w557112
  have w637352 : ∀ a b, (∑ c, Q a c • D c) (u b) = if a = b then 1 else 0 := by
    intro a b
    rw [w546005]
    have := congrFun (congrFun w187120 a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  refine ⟨fun a => ∑ c, Q a c • D c, w637352, ?_, ?_⟩
  · intro a b g
    show (∑ c, Q a c • D c) ((∑ c, Q b c • D c) g) = (∑ c, Q b c • D c) ((∑ c, Q a c • D c) g)
    set E := ⁅(∑ c, Q a c • D c), (∑ c, Q b c • D c)⁆ with w730890
    have w904687 : ∀ b', E (u b') = 0 := by
      intro b'
      rw [w730890, Derivation.commutator_apply, w637352 a b', w637352 b b']
      split_ifs <;> simp
    let e : Fin ν → K := fun c => E (y c)
    have h0 : Matrix.vecMul e M = 0 := by
      funext b'
      show ∑ c, E (y c) * D c (u b') = 0
      rw [← (w390363 hy hD).2 E (u b')]
      exact w904687 b'
    have he : e = Matrix.vecMul (Matrix.vecMul e M) Q := by
      rw [Matrix.vecMul_vecMul, w083861, Matrix.vecMul_one]
    rw [h0, Matrix.zero_vecMul] at he
    have w109029 : E g = 0 := by
      rw [(w390363 hy hD).2 E g]
      have : ∀ c, E (y c) = 0 := fun c => congrFun he c
      simp [this]
    rw [w730890, Derivation.commutator_apply, sub_eq_zero] at w109029
    exact w109029
  · intro u'
    have hm : (Matrix.of fun a b => (∑ c, Q a c • D c) (u' b)) = Q * Matrix.of fun a b => D a (u' b) := by
      ext a b
      rw [Matrix.of_apply, w546005, Matrix.mul_apply]
      rfl
    show (Matrix.of fun a b => D a (u' b)).det = M.det * (Matrix.of fun a b => (∑ c, Q a c • D c) (u' b)).det
    rw [hm, Matrix.det_mul, ← mul_assoc, ← Matrix.det_mul, w083861, Matrix.det_one, one_mul]

theorem w508229 (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) (c : Fin (ν + 1)) :
    v511422 D (fun b => (Fin.cons 1 y : Fin (ν + 1) → K) (c.succAbove b) / (Fin.cons 1 y : Fin (ν + 1) → K) c) *
      (Fin.cons 1 y : Fin (ν + 1) → K) c ^ (ν + 1) = (-1) ^ (c : ℕ) := by
  have hy0 : ∀ b, y b ≠ 0 := fun b hb => by
    have h := hD b b
    rw [hb, map_zero, if_pos rfl] at h
    exact zero_ne_one h
  cases c using Fin.cases with
  | zero =>
    have e : v511422 D (fun b => (Fin.cons 1 y : Fin (ν + 1) → K) ((0 : Fin (ν + 1)).succAbove b) /
        (Fin.cons 1 y : Fin (ν + 1) → K) 0) = 1 := by
      unfold v511422
      convert (Matrix.det_one : (1 : Matrix (Fin ν) (Fin ν) K).det = 1) using 2
      ext a b
      simp [hD, Matrix.one_apply]
    rw [e]
    simp
  | succ c' =>
    obtain ⟨n, rfl⟩ : ∃ n, ν = n + 1 := ⟨ν - 1, by have := c'.2; omega⟩
    have w846707 : y c' ≠ 0 := hy0 c'
    have hxc : (Fin.cons 1 y : Fin (n + 1 + 1) → K) c'.succ = y c' := Fin.cons_succ _ _ _
    rw [hxc]
    have e : v511422 D (fun b => (Fin.cons 1 y : Fin (n + 1 + 1) → K) (c'.succ.succAbove b) / y c') =
        (-1) ^ (c' : ℕ) * (-((y c')⁻¹ ^ 2)) * ((y c')⁻¹ ^ n) := by
      unfold v511422
      rw [Matrix.det_succ_column_zero, Finset.sum_eq_single c']
      · have w159613 : (Matrix.of fun a b => D a ((Fin.cons 1 y : Fin (n + 1 + 1) → K) (c'.succ.succAbove b) / y c')).submatrix
            c'.succAbove Fin.succ = (y c')⁻¹ • (1 : Matrix (Fin n) (Fin n) K) := by
          ext a b
          have w713276 : c'.succAbove a ≠ c' := Fin.succAbove_ne c' a
          simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succ_succAbove_succ, Fin.cons_succ,
            Derivation.leibniz_div, smul_eq_mul, hD, if_neg w713276, Fin.succAbove_right_inj, Matrix.smul_apply,
            Matrix.one_apply, mul_zero, sub_zero]
          split_ifs <;> simp only [mul_one, mul_zero, sub_zero, zero_mul] <;> field_simp
        rw [w159613, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
        simp only [Matrix.of_apply, Fin.succ_succAbove_zero, Fin.cons_zero, Derivation.leibniz_div, smul_eq_mul,
          Derivation.map_one_eq_zero, hD, if_pos rfl, ↓reduceIte]
        ring
      · intro i _ hi
        simp [Fin.succ_succAbove_zero, Derivation.leibniz_div, hD, hi]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [e, Fin.val_succ, pow_succ]
    have h2 : (y c')⁻¹ ^ (2 + n) * y c' ^ (2 + n) = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ w846707)]
    linear_combination (-(-1 : K) ^ (c' : ℕ)) * h2

theorem w632689 (D' : Fin ν → Derivation κ K K) (a : κ) (l : List (Fin ν)) (hl : l ≠ []) :
    w107538 D' l (algebraMap κ K a) = 0 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons i l ih =>
    rw [w213736]
    by_cases h : l = []
    · subst h
      rw [w525997]
      exact (D' i).map_algebraMap a
    · rw [ih h, map_zero]
theorem w434755 (α : Fin ν →₀ ℕ) : α.toMultiset.toList.length = α.degree := by
  rw [Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.degree_apply]
  rfl
theorem w421406 (ρ : K) (α : Fin ν →₀ ℕ) : (α.prod fun _ m => ρ ^ m) = ρ ^ α.degree := by
  rw [Finsupp.degree_apply, Finsupp.prod]
  exact Finset.prod_pow_eq_pow_sum _ _ _
theorem w321975 {D' : Fin ν → Derivation κ K K} (h : w469112 D') (ρ : K) : ∃ T : K →+* w418758 ν K,
    (∀ a : κ, T (algebraMap κ K a) = MvPowerSeries.C (algebraMap κ K a)) ∧ (∀ g, (T g).coeff 0 = g) ∧
    (∀ g a, (T g).coeff (Finsupp.single a 1) = ρ * D' a g) ∧ ∀ (O : ValuationSubring K) (N : ℕ) (g : K), (∀ q : ℚ, (q : K) ∈ O) →
      (∀ l : List (Fin ν), l.length ≤ N → O.valuation (ρ ^ l.length * w107538 D' l g) ≤ 1) → w488775 O N (T g) 1 := by
  obtain ⟨w744651, w404670⟩ := w813070 (k := κ) h
  have := w184273 κ K
  have hc : ∀ g (α : Fin ν →₀ ℕ), MvPowerSeries.coeff α (w744651 g) =
      w107538 D' α.toMultiset.toList g / ((α.prod fun _ n => n.factorial : ℕ) : K) := fun g α => by
    rw [eq_div_iff (w813029 κ K α), mul_comm, w404670]
  refine ⟨(MvPowerSeries.rescale (fun _ => ρ)).comp w744651, ?_, ?_, ?_, ?_⟩
  · intro a
    ext α
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C, hc]
    by_cases hα : α = 0
    · subst hα
      simp [w525997]
    · simp only [hα, ↓reduceIte]
      rw [w632689 D' a _ (fun h' => hα (by simpa using congrArg Multiset.toFinsupp (Multiset.toList_eq_nil.mp h'))), zero_div, mul_zero]
  · intro g
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, hc]
    simp [w525997]
  · intro g a
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, hc, Finsupp.toMultiset_single]
    simp [w213736, w525997]
  · intro O N g hq hg α hα
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, hc, w421406, mul_div_assoc', div_eq_mul_inv]
    have h1 := hg α.toMultiset.toList (by rw [w434755]; exact hα)
    rw [w434755] at h1
    have h2 : (((α.prod fun _ n => n.factorial : ℕ) : K))⁻¹ ∈ O := by
      have := hq (((α.prod fun _ n => n.factorial : ℕ) : ℚ))⁻¹
      push_cast at this ⊢
      exact this
    exact (O.valuation_le_one_iff _).2 (mul_mem ((O.valuation_le_one_iff _).1 h1) h2)
theorem w557998 (D₁ : Fin ν → Derivation κ K K) (u : Fin ν → K) :
    w527511 D₁ u = (∏ i, (u i)⁻¹) * v511422 D₁ u := by
  rw [w527511, v511422, ← Matrix.det_mul_row]
  congr 1
  ext a i
  simp [div_eq_inv_mul]
theorem w409556 (D₁ : Fin ν → Derivation κ K K) (u : Fin ν → K) (h : w527511 D₁ u ≠ 0) :
    v511422 D₁ u ≠ 0 ∧ ∀ i, u i ≠ 0 := by
  rw [w557998] at h
  refine ⟨right_ne_zero_of_mul h, fun i hi => ?_⟩
  apply left_ne_zero_of_mul h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, inv_zero])
theorem w559054 (O : ValuationSubring K) (D₁ : Fin ν → Derivation κ K K) (u : Fin ν → K)
    (h : ∀ i, O.valuation (u i) = 1) : O.valuation (w527511 D₁ u) = O.valuation (v511422 D₁ u) := by
  rw [w557998, map_mul, map_prod]
  simp [map_inv₀, h]
theorem w410547 (O : ValuationSubring K) (a b : K) (n : ℕ) (ha : a ≠ 0)
    (h : O.valuation b ≤ O.valuation a ^ (2 * n)) : O.valuation (((a ^ 2)⁻¹) ^ n * b) ≤ 1 := by
  have w573381 : O.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  rw [map_mul, map_pow, map_inv₀, map_pow]
  calc ((O.valuation a ^ 2)⁻¹) ^ n * O.valuation b ≤ ((O.valuation a ^ 2)⁻¹) ^ n * O.valuation a ^ (2 * n) :=
        by gcongr
    _ = 1 := by rw [inv_pow, ← pow_mul, inv_mul_cancel₀ (pow_ne_zero _ w573381)]
theorem w311487 (T : K →+* w418758 ν K) (ρ : K) (D₁ : Fin ν → Derivation κ K K)
    (h0 : ∀ g, (T g).coeff 0 = g) (h1 : ∀ g a, (T g).coeff (Finsupp.single a 1) = ρ * D₁ a g)
    (r : Fin (ν + 1) → K) (c : Fin (ν + 1)) (hr : r c = 1) :
    (w561243 fun a => T (r a)).det = (-1) ^ (c : ℕ) * ρ ^ ν * v511422 D₁ (fun b => r (c.succAbove b)) := by
  rw [Matrix.det_succ_row _ c, Finset.sum_eq_single 0]
  · have w908846 : (w561243 fun a => T (r a)) c 0 = 1 := by simp [w561243, h0, hr]
    have hsub : (w561243 fun a => T (r a)).submatrix c.succAbove (0 : Fin (ν + 1)).succAbove =
        Matrix.transpose (ρ • Matrix.of fun a b => D₁ a      (r (c.succAbove b))) := by
      ext b i
      rw [Matrix.submatrix_apply, Matrix.transpose_apply,    Matrix.smul_apply, Fin.succAbove_zero]
      simp only [w561243, Matrix.of_apply, Fin.cons_succ,    h1, smul_eq_mul]
    rw [w908846, hsub, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin]
    simp only [Fin.val_zero, add_zero, mul_one, v511422]
    ring
  · intro j _ hj
    cases j using Fin.cases with
    | zero => exact absurd rfl hj
    | succ i => simp [w561243, h1, hr]
  · intro h
    exact absurd (Finset.mem_univ _) h
theorem w773008 (T : K →+* w418758 ν K) (ρ : K) (D₁ : Fin ν → Derivation κ K K)
    (h0 : ∀ g, (T g).coeff 0 = g) (h1 : ∀ g a, (T g).coeff (Finsupp.single a 1) = ρ * D₁ a g)
    (x : Fin (ν + 1) → K) (c : Fin (ν + 1)) (hc : x c ≠ 0) :
    (w561243 fun a => T (x a / x c)).det = (-1) ^ (c : ℕ) * ρ ^ ν * v511422 D₁ (fun b => x (c.succAbove b) / x c) :=
  w311487 T ρ D₁ h0 h1 (fun a => x a / x c) c (div_self hc)
theorem w565379 (O : ValuationSubring K) (W r a b : O.ValueGroup) (j : ℕ)
    (h : W * r ^ (2 * ν) * a = 1) (hr : r ^ j ≤ b) (ha : a ≤ b) : 1 ≤ W ^ j * b ^ (j + 2 * ν) := by
  calc (1 : O.ValueGroup) = (W * r ^ (2 * ν) * a) ^ j := by rw [h, one_pow]
    _ = W ^ j * (r ^ j) ^ (2 * ν) * a ^ j := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 * ν) j]
    _ ≤ W ^ j * b ^ (2 * ν) * b ^ j := by gcongr
    _ = W ^ j * b ^ (j + 2 * ν) := by rw [pow_add, mul_assoc, mul_comm (b ^ (2 * ν))]

theorem w205434 (hy : IsTranscendenceBasis κ y) (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) (S₀ : Set K)
    (hS : S₀.Finite) (N j : ℕ) (hj : 0 < j) (x : Fin (ν + 1) → K) (hx : x = Fin.cons 1 y) : ∃ U : Finset (Fin ν → K),
    (∀ u ∈ U, w527511 D u ≠ 0) ∧ ∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → ∀ c, (∀ a, x a / x c ∈ O) → ∃ u ∈ U,
      (∀ i, O.valuation (u i) = 1) ∧ ∃ T : K →+* w418758 ν K, (∀ a : κ, T (algebraMap κ K a) = MvPowerSeries.C (algebraMap κ K a)) ∧
        (∀ g, (T g).coeff 0 = g) ∧ (∀ a, w488775 O N (T (x a / x c)) 1) ∧ (∀ g ∈ S₀, g ∈ O → w488775 O N (T g) 1) ∧
        1 ≤ O.valuation (w561243 fun a => T (x a / x c)).det ^ j * O.valuation (w527511 D u * x c ^ (ν + 1)) ^ (j + 2 * ν) := by
  classical
  subst hx
  set x : Fin (ν + 1) → K := Fin.cons 1 y with hxd
  have hy0 : ∀ b, y b ≠ 0 := fun b hb => by
    have h := hD b b
    rw [hb, map_zero, if_pos rfl] at h
    exact zero_ne_one h
  have hx0 : ∀ a, x a ≠ 0 := fun a => by
    refine Fin.cases ?_ (fun b => ?_) a
    · simp [x]
    · simp [x, hy0]
  have hjc : ∀ c : Fin (ν + 1), v511422 D (fun b => x (c.succAbove b) / x c) * x c ^ (ν + 1) = (-1) ^ (c : ℕ) :=
    fun c => w508229 hD c
  have w031166 : ∀ c : Fin (ν + 1), v511422 D (fun b => x (c.succAbove b) / x c) ≠ 0 := fun c h => by
    have h' := hjc c
    rw [h, zero_mul] at h'
    exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero) h'.symm
  choose w407988 w922757 w712107 w184798 using
    (fun u hu => w220018 hy hD hu : ∀ u : Fin ν → K, v511422 D u ≠ 0 → ∃ D' : Fin ν → Derivation κ K K,
      (∀ a b, D' a (u b) = if a = b then 1 else 0) ∧ w469112 D' ∧ ∀ u', v511422 D u' = v511422 D u * v511422 D' u')
  obtain ⟨S', hS'⟩ : ∃ S' : Set K, S' = S₀ ∪ {1} ∪ Set.range (fun q : Fin (ν + 1) × Fin (ν + 1) => x q.1 / x q.2) :=
    ⟨_, rfl⟩
  have w570366 : S'.Finite := hS' ▸ (hS.union (Set.finite_singleton 1)).union (Set.finite_range _)
  have w541549 : (1 : K) ∈ S' := by rw [hS']; exact Or.inl (Or.inr rfl)
  have w295588 : ∀ a c, x a / x c ∈ S' := fun a c => by rw [hS']; exact Or.inr ⟨(a, c), rfl⟩
  have w702513 : ∀ g ∈ S₀, g ∈ S' := fun g hg => by rw [hS']; exact Or.inl (Or.inl hg)
  choose w237649 w839557 w129278 using fun (u : Fin ν → K) (hu : v511422 D u ≠ 0) =>
    w490615 (w407988 u hu) u (w922757 u hu) ⊤ (fun _ _ _ => Subfield.mem_top _) (fun _ => Subfield.mem_top _) S' w570366
      (fun _ _ => Subfield.mem_top _) N
  obtain ⟨w319538, w257561⟩ : ∃ w319538 : (Fin ν → K) → Finset (Fin ν → K),
      w319538 = fun u => if hu : v511422 D u ≠ 0 then w237649 u hu else ∅ := ⟨_, rfl⟩
  have w435384 : ∀ u u', u' ∈ w319538 u → ∃ hu : v511422 D u ≠ 0, u' ∈ w237649 u hu := fun u u' h => by
    by_cases hu : v511422 D u ≠ 0
    · refine ⟨hu, ?_⟩
      have e : w319538 u = w237649 u hu := by rw [w257561]; exact dif_pos hu
      rwa [e] at h
    · have e : w319538 u = ∅ := by rw [w257561]; exact dif_neg hu
      rw [e] at h
      simp at h
  obtain ⟨Lv, w387506, w707084⟩ : ∃ Lv : Fin (ν + 1) → ℕ → Finset (Fin ν → K),
      (∀ c, Lv c 0 = {fun b => x (c.succAbove b) / x c}) ∧ ∀ c i, Lv c (i + 1) = (Lv c i).biUnion w319538 :=
    ⟨fun c i => Nat.rec {fun b => x (c.succAbove b) / x c} (fun _ s => s.biUnion w319538) i, fun _ => rfl, fun _ _ => rfl⟩
  have hinv : ∀ c i, ∀ u ∈ Lv c i, v511422 D u ≠ 0 ∧ ∀ k, u k ≠ 0 := by
    intro c i
    induction i with
    | zero =>
      intro u hu
      rw [w387506, Finset.mem_singleton] at hu
      subst hu
      exact ⟨w031166 c, fun k => div_ne_zero (hx0 _) (hx0 _)⟩
    | succ i ih =>
      intro u' hu'
      rw [w707084, Finset.mem_biUnion] at hu'
      obtain ⟨u, hu, h'⟩ := hu'
      obtain ⟨hu0, h''⟩ := w435384 u u' h'
      obtain ⟨h1, h2⟩ := w409556 _ _ (w839557 u hu0 u' h'').1
      exact ⟨by rw [w184798 u hu0 u']; exact mul_ne_zero hu0 h1, h2⟩
  refine ⟨Finset.univ.biUnion fun c => Lv c j, fun u hu => ?_, fun O hO c hc => ?_⟩
  · rw [Finset.mem_biUnion] at hu
    obtain ⟨c, -, hu⟩ := hu
    obtain ⟨h1, h2⟩ := hinv c j u hu
    rw [w557998]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => inv_ne_zero (h2 k)) h1
  have w424931 : ∀ u : Fin ν → K, ∃ u' : Fin ν → K, v511422 D u ≠ 0 → (∀ k, u k ∈ O) → ∃ hu : v511422 D u ≠ 0,
      u' ∈ w319538 u ∧ (∀ k, O.valuation (u' k) = 1) ∧ 1 ≤ O.valuation (w527511 (w407988 u hu) u') ∧
      ∀ l : List (Fin ν), l.length ≤ N → ∀ g ∈ S', g ∈ O →
        O.valuation (w107538 (w407988 u hu) l g) ≤ O.valuation (w527511 (w407988 u hu) u') ^ (2 * l.length) := by
    intro u
    by_cases hu : v511422 D u ≠ 0
    · by_cases w494166 : ∀ k, u k ∈ O
      · obtain ⟨u', hu', h1, h2, h3⟩ := w129278 u hu O w494166 1 w541549 one_ne_zero
        refine ⟨u', fun _ _ => ⟨hu, ?_, fun k => ?_, h2, fun l hl g hg w964395 => (h3 l hl).1 g hg w964395⟩⟩
        · have e : w319538 u = w237649 u hu := by rw [w257561]; exact dif_pos hu
          rw [e]
          exact hu'
        · rcases h1 k with e | e
          · exact e
          · rw [e, map_one]
      · exact ⟨u, fun _ h => absurd h w494166⟩
    · exact ⟨u, fun h => absurd h hu⟩
  choose f hf using w424931
  obtain ⟨p, hp0, hpS⟩ : ∃ p : ℕ → Fin ν → K, p 0 = (fun b => x (c.succAbove b) / x c) ∧ ∀ i, p (i + 1) = f (p i) :=
    ⟨fun i => f^[i] (fun b => x (c.succAbove b) / x c), rfl, fun i => Function.iterate_succ_apply' f i _⟩
  have hQ : ∀ i, p i ∈ Lv c i ∧ ∀ k, p i k ∈ O := by
    intro i
    induction i with
    | zero => exact ⟨by rw [hp0, w387506]; exact Finset.mem_singleton_self _, fun k => by rw [hp0]; exact hc _⟩
    | succ i ih =>
      obtain ⟨hu, h1, h2, -⟩ := hf (p i) (hinv c i _ ih.1).1 ih.2
      rw [hpS]
      refine ⟨?_, fun k => (O.valuation_le_one_iff _).1 (h2 k).le⟩
      rw [w707084, Finset.mem_biUnion]
      exact ⟨p i, ih.1, h1⟩
  have hG : ∀ i, ∃ hu : v511422 D (p i) ≠ 0, p (i + 1) ∈ w319538 (p i) ∧ (∀ k, O.valuation (p (i + 1) k) = 1) ∧
      1 ≤ O.valuation (w527511 (w407988 (p i) hu) (p (i + 1))) ∧ ∀ l : List (Fin ν), l.length ≤ N → ∀ g ∈ S', g ∈ O →
        O.valuation (w107538 (w407988 (p i) hu) l g) ≤ O.valuation (w527511 (w407988 (p i) hu) (p (i + 1))) ^ (2 * l.length) :=
    fun i => by rw [hpS]; exact hf (p i) (hinv c i _ (hQ i).1).1 (hQ i).2
  choose hu hnx hunit hR1 w197245 using hG
  obtain ⟨w829812, w666257⟩ : ∃ w829812 : ℕ → O.ValueGroup, ∀ i, w829812 i = O.valuation (w527511 (w407988 (p i) (hu i)) (p (i + 1))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨J, w513829⟩ : ∃ J : ℕ → O.ValueGroup, ∀ i, J i = O.valuation (v511422 D (p i)) * O.valuation (x c) ^ (ν + 1) :=
    ⟨_, fun _ => rfl⟩
  have hv1 : O.valuation ((-1 : K) ^ (c : ℕ)) = 1 := by rw [map_pow, Valuation.map_neg, map_one, one_pow]
  have w632629 : J 0 = 1 := by rw [w513829, hp0, ← map_pow, ← map_mul, hjc, hv1]
  have w337794 : ∀ i, J (i + 1) = J i * w829812 i := fun i => by
    rw [w513829, w513829, w666257, w184798 (p i) (hu i) (p (i + 1)), map_mul, ← w559054 O _ _ (hunit i)]
    exact mul_right_comm _ _ _
  have w691849 : ∀ i, 1 ≤ w829812 i := fun i => by rw [w666257]; exact hR1 i
  have w432093 : ∀ m, J m = ∏ i ∈ Finset.range m, w829812 i := by
    intro m
    induction m with
    | zero => rw [w632629, Finset.prod_range_zero]
    | succ m ih => rw [w337794, ih, Finset.prod_range_succ]
  have w996226 : Monotone J := monotone_nat_of_le_succ fun i => by
    rw [w337794]
    exact le_mul_of_one_le_right' (w691849 i)
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨i0, w802658, w159613⟩ := (Finset.range (j' + 1)).exists_min_image w829812 ⟨0, by simp⟩
  have w462571 : w829812 i0 ^ (j' + 1) ≤ J (j' + 1) := by
    rw [w432093]
    have h := Finset.pow_card_le_prod (Finset.range (j' + 1)) w829812 (w829812 i0) w159613
    rwa [Finset.card_range] at h
  have w815212 : J i0 ≤ J (j' + 1) := w996226 (Finset.mem_range.1 w802658).le
  have w860777 : w527511 (w407988 (p i0) (hu i0)) (p (i0 + 1)) ≠ 0 := by
    obtain ⟨hu', h'⟩ := w435384 _ _ (hnx i0)
    exact (w839557 (p i0) hu' _ h').1
  obtain ⟨T, w807069, w404670, w857782, w703352⟩ := w321975 (w712107 (p i0) (hu i0)) ((w527511 (w407988 (p i0) (hu i0)) (p (i0 + 1)) ^ 2)⁻¹)
  have w700477 : ∀ g ∈ S', g ∈ O → w488775 O N (T g) 1 := fun g hg w964395 =>
    w703352 O N g hO fun l hl => w410547 O _ _ _ w860777 (w197245 i0 l hl g hg w964395)
  refine ⟨p (j' + 1), Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, (hQ _).1⟩, hunit j', T, w807069, w404670,
    fun a => w700477 _ (w295588 a c) (hc a), fun g hg w964395 => w700477 g (w702513 g hg) w964395, ?_⟩
  have hlast : O.valuation (w527511 D (p (j' + 1)) * x c ^ (ν + 1)) = J (j' + 1) := by
    rw [w513829, map_mul, w559054 O _ _ (hunit j'), map_pow]
  rw [hlast]
  refine w565379 O _ (w829812 i0) (J i0) _ _ ?_ w462571 w815212
  rw [w773008 T _ _ w404670 w857782 x c (hx0 c), w513829, w666257]
  have hch := hjc c
  rw [w184798 (p i0) (hu i0) (fun b => x (c.succAbove b) / x c)] at hch
  have w573381 := congrArg O.valuation hch
  rw [hv1, map_mul, map_mul, map_pow] at w573381
  have hr0 : O.valuation (w527511 (w407988 (p i0) (hu i0)) (p (i0 + 1))) ≠ 0 := (Valuation.ne_zero_iff _).2 w860777
  simp only [map_mul, map_pow, map_inv₀, Valuation.map_neg, map_one, one_pow, one_mul]
  calc ((O.valuation (w527511 (w407988 (p i0) (hu i0)) (p (i0 + 1))) ^ 2)⁻¹) ^ ν *
        O.valuation (v511422 (w407988 (p i0) (hu i0)) fun b => x (c.succAbove b) / x c) *
        O.valuation (w527511 (w407988 (p i0) (hu i0)) (p (i0 + 1))) ^ (2 * ν) *
        (O.valuation (v511422 D (p i0)) * O.valuation (x c) ^ (ν + 1))
      = (((O.valuation (w527511 (w407988 (p i0) (hu i0)) (p (i0 + 1))) ^ 2)⁻¹) ^ ν *
          O.valuation (w527511 (w407988 (p i0) (hu i0)) (p (i0 + 1))) ^ (2 * ν)) *
        (O.valuation (v511422 D (p i0)) * O.valuation (v511422 (w407988 (p i0) (hu i0)) fun b => x (c.succAbove b) / x c) *
          O.valuation (x c) ^ (ν + 1)) := by ac_rfl
    _ = 1 := by rw [w573381, mul_one, inv_pow, ← pow_mul, inv_mul_cancel₀ (pow_ne_zero _ hr0)]

end
end w985791.w524132.w441089
