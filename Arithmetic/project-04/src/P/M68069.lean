import P.M37481
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial E291425
noncomputable section
variable {k K ι : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {τ : ℕ}

def w469112 (D : ι → Derivation k K K) : Prop := ∀ a b g, D a (D b g) = D b (D a g)
theorem w168873 {D : ι → Derivation k K K} (h : w469112 D) {l l' : List ι} (p : l.Perm l') (g : K) :
    w107538 D l g = w107538 D l' g := by
  induction p with
  | nil => rfl
  | cons x _ ih =>
    simp only [w107538, List.foldr_cons] at ih ⊢
    rw [ih]
  | swap x y l =>
    simp only [w107538, List.foldr_cons]
    exact h y x _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
theorem w525997 (D : ι → Derivation k K K) (g : K) : w107538 D [] g = g := rfl

theorem w213736 (D : ι → Derivation k K K) (i : ι) (l : List ι) (g : K) :
    w107538 D (i :: l) g = D i (w107538 D l g) := rfl

theorem w069972 (D : ι → Derivation k K K) (l : List ι) (i : ι) (g : K) :
    w107538 D (l ++ [i]) g = w107538 D l (D i g) := by
  unfold w107538
  rw [List.foldr_append]
  rfl

theorem w199599 (D : ι → Derivation k K K) (l : List ι) (a b : K) :
    w107538 D l (a + b) = w107538 D l a + w107538 D l b := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [w213736, w213736, w213736, ih, map_add]

theorem w985345 (D : ι → Derivation k K K) (l : List ι) : w107538 D l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [w213736, ih, map_zero]

theorem w249819 (D : ι → Derivation k K K) (l : List ι) :
    w107538 D l 1 = if l = [] then 1 else 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [w213736, ih]
    by_cases hl : l = [] <;> simp [hl, Derivation.map_one_eq_zero]

theorem w184273 (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] : CharZero K :=
  charZero_of_injective_algebraMap (algebraMap k K).injective

theorem w165987 {D : ι → Derivation k K K} (h : w469112 D) (α : ι →₀ ℕ) (i : ι) (g : K) :
    w107538 D (α + Finsupp.single i 1).toMultiset.toList g = w107538 D α.toMultiset.toList (D i g) := by
  rw [← w069972]
  apply w168873 h
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList,
    Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul, Multiset.coe_singleton]

theorem w813029 (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (α : ι →₀ ℕ) :
    ((α.prod fun _ n => n.factorial : ℕ) : K) ≠ 0 := by
  have := w184273 k K
  rw [Nat.cast_ne_zero, Finsupp.prod]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _

theorem w763744 [Fintype ι] (β : ι →₀ ℕ) (i : ι) :
    ((β + Finsupp.single i 1).prod fun _ n => n.factorial : ℕ) = (β i + 1) * (β.prod fun _ n => n.factorial) := by
  classical
  rw [Finsupp.prod_fintype _ _ (fun _ => rfl), Finsupp.prod_fintype _ _ (fun _ => rfl),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => (β j).factorial) (Finset.mem_univ i),
    Finset.prod_congr rfl (fun j hj => by
      rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm (Finset.ne_of_mem_erase hj)), add_zero])]
  simp [Nat.factorial_succ, mul_assoc]

theorem w320014 (f : MvPowerSeries ι K) (i : ι) (α : ι →₀ ℕ) (hα : α i ≠ 0) :
    MvPowerSeries.coeff α (MvPowerSeries.X i * f) = MvPowerSeries.coeff (α - Finsupp.single i 1) f := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul,
    if_pos (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hα)), one_mul]

theorem w719880 [Fintype ι] {D : ι → Derivation k K K} (h : w469112 D) (T : K → MvPowerSeries ι K)
    (hT : ∀ g α, MvPowerSeries.coeff α (T g) =
      w107538 D α.toMultiset.toList g / ((α.prod fun _ n => n.factorial : ℕ) : K)) (i : ι) (g : K) (α : ι →₀ ℕ) :
    MvPowerSeries.coeff α (MvPowerSeries.X i * T (D i g)) = (α i : K) * MvPowerSeries.coeff α (T g) := by
  by_cases hα : α i = 0
  · have hle : ¬ Finsupp.single i 1 ≤ α := by rw [Finsupp.single_le_iff]; omega
    rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, if_neg hle, hα, Nat.cast_zero, zero_mul]
  · have hle : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hα)
    obtain ⟨β, rfl⟩ : ∃ β, α = β + Finsupp.single i 1 := ⟨α - Finsupp.single i 1, (tsub_add_cancel_of_le hle).symm⟩
    rw [w320014 _ _ _ hα, add_tsub_cancel_right, hT, hT, w165987 h,
      w763744]
    have h1 := w813029 k K β
    have h2 : ((β i : K) + 1) ≠ 0 := by
      have := w184273 k K
      exact_mod_cast Nat.succ_ne_zero (β i)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    push_cast
    field_simp

theorem w296200 [Fintype ι] {D : ι → Derivation k K K} (h : w469112 D) (T : K → MvPowerSeries ι K)
    (hT : ∀ g α, MvPowerSeries.coeff α (T g) =
      w107538 D α.toMultiset.toList g / ((α.prod fun _ n => n.factorial : ℕ) : K))
    (w417210 : ∀ a b α, MvPowerSeries.coeff α (T (a + b)) = MvPowerSeries.coeff α (T a) + MvPowerSeries.coeff α (T b))
    (α : ι →₀ ℕ) : ∀ a b, MvPowerSeries.coeff α (T (a * b)) = MvPowerSeries.coeff α (T a * T b) := by
  classical
  have := w184273 k K
  induction α using WellFoundedLT.induction with
  | _ α ih =>
  intro a b
  by_cases h0 : α = 0
  · subst h0
    rw [MvPowerSeries.coeff_mul, Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton, hT, hT, hT]
    simp [w525997]
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp h0
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
    have hle : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    have hlt : α - Finsupp.single i 1 < α := by
      refine lt_of_le_of_ne tsub_le_self fun he => ?_
      have := congrArg (fun f => f i) he
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at this
      omega
    have hK : (α i : K) ≠ 0 := Nat.cast_ne_zero.mpr hi
    apply mul_left_cancel₀ hK
    rw [← w719880 h T hT, w320014 _ _ _ hi, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      w417210, ih _ hlt, ih _ hlt, ← w320014 _ _ _ hi, ← w320014 _ _ _ hi,
      show MvPowerSeries.X i * (T a * T (D i b)) = T a * (MvPowerSeries.X i * T (D i b)) by ring,
      show MvPowerSeries.X i * (T b * T (D i a)) = (MvPowerSeries.X i * T (D i a)) * T b by ring,
      MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [w719880 h T hT, w719880 h T hT]
    have hs : α i = p.1 i + p.2 i := by
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, Finsupp.add_apply]
    rw [hs]
    push_cast
    ring

theorem w813070 [Fintype ι] {D : ι → Derivation k K K} (h : w469112 D) : ∃ T : K →+* MvPowerSeries ι K, ∀ g α,
    ((α.prod fun _ n => n.factorial : ℕ) : K) * MvPowerSeries.coeff α (T g) = w107538 D α.toMultiset.toList g := by
  have := w184273 k K
  let T : K → MvPowerSeries ι K := fun g α =>
    w107538 D α.toMultiset.toList g / ((α.prod fun _ n => n.factorial : ℕ) : K)
  have hT : ∀ g α, MvPowerSeries.coeff α (T g) =
      w107538 D α.toMultiset.toList g / ((α.prod fun _ n => n.factorial : ℕ) : K) := fun _ _ => rfl
  have w417210 : ∀ a b α, MvPowerSeries.coeff α (T (a + b)) =
      MvPowerSeries.coeff α (T a) + MvPowerSeries.coeff α (T b) := by
    intro a b α
    rw [hT, hT, hT, w199599, add_div]
  classical
  refine ⟨{ toFun := T, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · ext α
    rw [hT, w249819, MvPowerSeries.coeff_one]
    by_cases hα : α = 0
    · simp [hα]
    · simp only [hα, Multiset.toList_eq_nil, if_false]
      rw [if_neg (fun h' => hα (by simpa using congrArg Multiset.toFinsupp h')), zero_div]
  · intro a b
    ext α
    exact w296200 h T hT w417210 α a b
  · ext α
    rw [hT, w985345]
    simp
  · intro a b
    ext α
    rw [map_add, w417210]
  · intro g α
    change _ * MvPowerSeries.coeff α (T g) = _
    rw [hT, mul_div_cancel₀ _ (w813029 k K α)]
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w758252 {s : ι → K} (hs : IsTranscendenceBasis k s) :
    Algebra.FormallyEtale (Algebra.adjoin k (Set.range s)) K := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have h1 : Algebra.FormallyEtale (Algebra.adjoin k (Set.range s))
      (IntermediateField.adjoin k (Set.range s)) := .of_isLocalization (nonZeroDivisors _)
  have := hs.isAlgebraic_field
  have h2 : Algebra.FormallyEtale (IntermediateField.adjoin k (Set.range s)) K :=
    .of_isSeparable _ _
  exact .comp _ (IntermediateField.adjoin k (Set.range s)) _

theorem w896000 [DecidableEq ι] {s : ι → K} (hs : AlgebraicIndependent k s) (a : ι) :
    ∃ d : Derivation k (Algebra.adjoin k (Set.range s)) K,
      ∀ b, d ⟨s b, Algebra.subset_adjoin ⟨b, rfl⟩⟩ = if a = b then 1 else 0 := by
  classical
  have hx : ∀ x : Algebra.adjoin k (Set.range s),
      algebraMap (Algebra.adjoin k (Set.range s)) K x = aeval s (hs.aevalEquiv.symm x) := by
    intro x
    rw [← hs.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
  let L : Algebra.adjoin k (Set.range s) →ₗ[k] K :=
    (aeval s).toLinearMap ∘ₗ (pderiv a).toLinearMap ∘ₗ hs.aevalEquiv.symm.toLinearMap
  have hp : ∀ p, ((pderiv a : Derivation k (MvPolynomial ι k) (MvPolynomial ι k)) :
      MvPolynomial ι k →ₗ[k] MvPolynomial ι k) p = pderiv a p := fun _ => rfl
  refine ⟨Derivation.mk' L fun x y => ?_, fun b => ?_⟩
  · simp only [L, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul,
      hp, Derivation.leibniz, smul_eq_mul, AlgHom.toLinearMap_apply, map_add, Algebra.smul_def, hx]
  · have hb : hs.aevalEquiv.symm ⟨s b, Algebra.subset_adjoin ⟨b, rfl⟩⟩ = X b := by
      rw [AlgEquiv.symm_apply_eq]
      apply Subtype.ext
      have := hs.algebraMap_aevalEquiv (X b)
      rw [aeval_X] at this
      exact this.symm
    show L _ = _
    simp only [L, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, hb, hp, pderiv_X,
      AlgHom.toLinearMap_apply, Pi.single_apply]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]

theorem w326537 [Fintype ι] [DecidableEq ι] {s : ι → K} (hs : IsTranscendenceBasis k s) : ∃ D : ι → Derivation k K K,
    ∀ a b, D a (s b) = if a = b then 1 else 0 := by
  classical
  have := w758252 hs
  choose d hd using fun a => w896000 hs.1 a
  refine ⟨fun a => ((LinearMap.liftBaseChange K (d a).liftKaehlerDifferential) ∘ₗ
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k
        (Algebra.adjoin k (Set.range s)) K).symm.toLinearMap).compDer
      (KaehlerDifferential.D k K), fun a b => ?_⟩
  have e : s b = algebraMap (Algebra.adjoin k (Set.range s)) K
      ⟨s b, Algebra.subset_adjoin ⟨b, rfl⟩⟩ := rfl
  rw [e]
  show (LinearMap.liftBaseChange K (d a).liftKaehlerDifferential)
    ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Algebra.adjoin k (Set.range s)) K).symm
      (KaehlerDifferential.D k K (algebraMap (Algebra.adjoin k (Set.range s)) K _))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D, hd]
theorem w545780 (Δ : Derivation k K K) (F : IntermediateField k K) (hF : ∀ x ∈ F, Δ x = 0) (g : K)
    (hg : IsAlgebraic F g) : Δ g = 0 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let Δ' : Derivation F K K :=
    { toFun := Δ
      map_add' := fun x y => Δ.map_add x y
      map_smul' := fun c x => by
        simp only [Algebra.smul_def, RingHom.id_apply, Δ.leibniz, smul_eq_mul]
        have : Δ (algebraMap F K c) = 0 := hF _ c.2
        rw [this, Algebra.algebraMap_self, RingHom.id_apply]; ring
      map_one_eq_zero' := Δ.map_one_eq_zero
      leibniz' := fun x y => Δ.leibniz x y }
  have hint := hg.isIntegral
  have hsep : (minpoly F g).Separable := (minpoly.irreducible hint).separable
  have h1 := Δ'.map_aeval (minpoly F g) g
  rw [minpoly.aeval, map_zero] at h1
  have h2 := hsep.aeval_derivative_ne_zero (minpoly.aeval F g)
  have h3 : Δ' g = Δ g := rfl
  rw [h3, smul_eq_mul] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left h2

theorem w941950 {s : ι → K} (hs : IsTranscendenceBasis k s) (Δ : Derivation k K K)
    (hΔ : ∀ a, Δ (s a) = 0) (g : K) : Δ g = 0 := by
  have alg := hs.isAlgebraic_field
  refine w545780 Δ (IntermediateField.adjoin k (Set.range s)) (fun x hx => ?_) g
    (alg.isAlgebraic g)
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hΔ a
  | algebraMap x => exact Δ.map_algebraMap x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [Δ.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

theorem w390363 [Fintype ι] [DecidableEq ι] {s : ι → K} (hs : IsTranscendenceBasis k s) {D : ι → Derivation k K K}
    (h : ∀ a b, D a (s b) = if a = b then 1 else 0) : w469112 D ∧ ∀ (E : Derivation k K K) g, E g = ∑ a, E (s a) * D a g := by
  constructor
  · intro a b g
    have := w941950 hs ⁅D a, D b⁆ (fun c => by
      rw [Derivation.commutator_apply, h, h]; split_ifs <;> simp) g
    rw [Derivation.commutator_apply, sub_eq_zero] at this
    exact this
  · intro E g
    have key : ∀ x, (∑ a, E (s a) • D a) x = ∑ a, E (s a) * D a x := fun x => by
      show ((Derivation.coeFnAddMonoidHom : Derivation k K K →+ (K → K)) (∑ a, E (s a) • D a)) x = _
      rw [map_sum, Finset.sum_apply]
      rfl
    have := w941950 hs (E - ∑ a, E (s a) • D a) (fun c => by
      rw [Derivation.sub_apply, key]; simp [h]) g
    rw [Derivation.sub_apply, key, sub_eq_zero] at this
    exact this

def w553789 (v : w877358 k K) (g : K) (x : ℝ) : Prop := g = 0 ∨ x ≤ v.v121985 g
def w022940 (v : w877358 k K) (D : ι → Derivation k K K) (r c : ℝ) (g : K) : Prop :=
  ∀ l, w553789 v (w107538 D l g) (-c - r * l.length)

section
variable {v : w877358 k K} {D : ι → Derivation k K K} {r c c' : ℝ} {g g' : K}
theorem w552639 (D : ι → Derivation k K K) (l : List ι) (a : ι) (x : K) :
    w107538 D (l ++ [a]) x = w107538 D l (D a x) := by
  simp [w107538, List.foldr_append]

theorem w841335 (D : ι → Derivation k K K) (l : List ι) (x y : K) :
    w107538 D l (x + y) = w107538 D l x + w107538 D l y := by
  induction l with
  | nil => simp [w107538]
  | cons a l ih =>
    have e : ∀ z : K, w107538 D (a :: l) z = D a (w107538 D l z) := fun z => by simp [w107538]
    rw [e, e, e, ih, map_add]

theorem w824040 (v : w877358 k K) (x : K) (t : ℝ) : w553789 v x t ↔ v.w961495 x ⌈t⌉ := by
  rw [w553789, v.w520643, Int.ceil_le]

theorem w178259 (v : w877358 k K) {x y : K} {t : ℝ} (hx : w553789 v x t) (hy : w553789 v y t) :
    w553789 v (x + y) t := by
  rw [w824040] at *
  exact hx.add hy

theorem w606868 (v : w877358 k K) {x y : K} {s t : ℝ} (hx : w553789 v x s) (hy : w553789 v y t) :
    w553789 v (x * y) (s + t) := by
  rw [w824040] at *
  exact (hx.mul hy).mono (Int.ceil_add_le s t)

theorem w331263 (v : w877358 k K) {x : K} {s t : ℝ} (hx : w553789 v x t) (h : s ≤ t) :
    w553789 v x s := by
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (h.trans hx)

theorem w022940.mul (h : w022940 v D r c g) (h' : w022940 v D r c' g') : w022940 v D r (c + c') (g * g') := by
  intro l
  induction l using List.reverseRecOn generalizing c c' g g' with
  | nil =>
    have := w606868 v (h []) (h' [])
    simp only [w107538, List.foldr_nil, List.length_nil, Nat.cast_zero, mul_zero, sub_zero] at this ⊢
    refine w331263 v this (le_of_eq ?_)
    ring
  | append_singleton l a ih =>
    have w838079 : ∀ {c₀ : ℝ} {g₀ : K}, w022940 v D r c₀ g₀ → w022940 v D r (c₀ + r) (D a g₀) := by
      intro c₀ g₀ h₀ m
      have := h₀ (m ++ [a])
      rw [w552639] at this
      refine w331263 v this (le_of_eq ?_)
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      ring
    rw [w552639, Derivation.leibniz, smul_eq_mul, smul_eq_mul, w841335]
    have e : -(c + c') - r * ((l ++ [a]).length : ℝ) = -(c + (c' + r)) - r * (l.length : ℝ) := by
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      ring
    have e' : -(c + c') - r * ((l ++ [a]).length : ℝ) = -(c' + (c + r)) - r * (l.length : ℝ) := by
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      ring
    refine w178259 v ?_ ?_
    · rw [e]; exact ih h (w838079 h')
    · rw [e']
      exact ih h' (w838079 h)
theorem w605935 (v : w877358 k K) (g : K) (x : ℝ) : w553789 v g x ↔ v.w961495 g ⌈x⌉ := by
  rw [v.w520643, w553789, Int.ceil_le]
theorem w538112 (v : w877358 k K) {g : K} {x y : ℝ} (h : w553789 v g x) (hyx : y ≤ x) : w553789 v g y :=
  h.imp id (fun h => hyx.trans h)
theorem w981316 (v : w877358 k K) {g g' : K} {x : ℝ} (h : w553789 v g x) (h' : w553789 v g' x) :
    w553789 v (g + g') x := by
  rw [w605935] at h h' ⊢
  exact h.add h'
theorem w381368 (D : ι → Derivation k K K) (a : ι) (l : List ι) (g : K) :
    w955610.w107538 D (a :: l) g = D a (w955610.w107538 D l g) := rfl
theorem w614649 (D : ι → Derivation k K K) (l l' : List ι) (g : K) :
    w955610.w107538 D (l ++ l') g = w955610.w107538 D l (w955610.w107538 D l' g) := by
  simp [w955610.w107538, List.foldr_append]
theorem w080045 (D : ι → Derivation k K K) (l : List ι) (g g' : K) :
    w955610.w107538 D l (g + g') = w955610.w107538 D l g + w955610.w107538 D l g' := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [w381368, w381368, w381368, ih, map_add]
theorem w378646 (D : ι → Derivation k K K) (l : List ι) (c : k) :
    ∃ c' : k, w955610.w107538 D l (algebraMap k K c) = algebraMap k K c' := by
  induction l with
  | nil => exact ⟨c, rfl⟩
  | cons a l ih =>
    obtain ⟨c', e⟩ := ih
    exact ⟨0, by rw [w381368, e, Derivation.map_algebraMap, map_zero]⟩
theorem w022940.add (h : w022940 v D r c g) (h' : w022940 v D r c g') : w022940 v D r c (g + g') := by
  intro l
  rw [w080045]
  exact w981316 v (h l) (h' l)
theorem w022940.w107538 (h : w022940 v D r c g) (a) : w022940 v D r (c + r) (D a g) := by
  intro l
  have e : w955610.w107538 D l (D a g) = w955610.w107538 D (l ++ [a]) g := by
    rw [w614649]; rfl
  rw [e]
  refine w538112 v (h _) ?_
  rw [List.length_append, List.length_singleton]
  push_cast
  linarith
theorem w022940.mono {r' : ℝ} (h : w022940 v D r c g) (hr : r ≤ r') (hc : c ≤ c') : w022940 v D r' c' g := by
  intro l
  refine w538112 v (h l) ?_
  have h0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have h1 : r * l.length ≤ r' * l.length := mul_le_mul_of_nonneg_right hr h0
  linarith
theorem w952091 (v : w877358 k K) (D : ι → Derivation k K K) (r : ℝ) :
    ∃ A : Subalgebra k K, ∀ g, g ∈ A ↔ w022940 v D r 0 g := by
  refine ⟨{ carrier := {g | w022940 v D r 0 g}
            mul_mem' := fun {a b} (ha : w022940 v D r 0 a) (hb : w022940 v D r 0 b) => by
              have := w022940.mul ha hb
              rwa [add_zero] at this
            add_mem' := fun {a b} (ha : w022940 v D r 0 a) (hb : w022940 v D r 0 b) => w022940.add ha hb
            algebraMap_mem' := fun c => ?_ }, fun g => Iff.rfl⟩
  show w022940 v D r 0 (algebraMap k K c)
  intro l
  cases l with
  | nil => exact Or.inr (by simp [w955610.w107538])
  | cons a l =>
    left
    obtain ⟨c', e⟩ := w378646 D l c
    rw [w381368, e, Derivation.map_algebraMap]
theorem w924627 (g : K) (x : ℝ) : w553789 v g x ↔ v.w961495 g ⌈x⌉ := by
  rw [w553789, w877358.w520643, Int.ceil_le]

theorem w195904 {a b : K} {x y : ℝ} (ha : w553789 v a x) (hb : w553789 v b y) :
    w553789 v (a * b) (x + y) := by
  rw [w924627] at *
  exact (ha.mul hb).mono (Int.ceil_add_le x y)

theorem w850914 (r : ℝ) {g h : MvPowerSeries ι K}
    (hg : ∀ α, w553789 v (MvPowerSeries.coeff α g) (-r * α.degree))
    (hh : ∀ α, w553789 v (MvPowerSeries.coeff α h) (-r * α.degree)) (α : ι →₀ ℕ) :
    w553789 v (MvPowerSeries.coeff α (g * h)) (-r * α.degree) := by
  classical
  rw [MvPowerSeries.coeff_mul, w924627]
  refine w877358.w961495.v078602 fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have e : -r * (α.degree : ℝ) = -r * (p.1.degree : ℝ) + -r * (p.2.degree : ℝ) := by
    rw [← hp, map_add, Nat.cast_add]; ring
  rw [e, ← w924627]
  exact w195904 (hg p.1) (hh p.2)

theorem w488166 (r : ℝ) {g h : MvPowerSeries ι K}
    (hg : ∀ α, w553789 v (MvPowerSeries.coeff α g) (-r * α.degree))
    (hh : ∀ α, w553789 v (MvPowerSeries.coeff α h) (-r * α.degree)) (α : ι →₀ ℕ) :
    w553789 v (MvPowerSeries.coeff α (g - h)) (-r * α.degree) := by
  rw [map_sub, w924627]
  exact ((w924627 _ _).1 (hg α)).v121055 ((w924627 _ _).1 (hh α))

theorem w460651 (r : ℝ) {c f p : MvPowerSeries ι K}
    (h : ∀ n α, w553789 v (MvPowerSeries.coeff α (c * f ^ n)) (-r * α.degree))
    (hp : ∀ α, w553789 v (MvPowerSeries.coeff α p) (-r * α.degree)) (n j : ℕ) (α : ι →₀ ℕ) :
    w553789 v (MvPowerSeries.coeff α (c * f ^ j * (f - p) ^ n)) (-r * α.degree) := by
  induction n generalizing j α with
  | zero => simpa using h j α
  | succ n ih =>
    have e : c * f ^ j * (f - p) ^ (n + 1) =
        c * f ^ (j + 1) * (f - p) ^ n - c * f ^ j * (f - p) ^ n * p := by ring
    rw [e]
    exact w488166 r (ih (j + 1)) (w850914 r (ih j) hp) α

theorem w948534 (m : MonomialOrder ι) {g h : MvPowerSeries ι K} {γ β : ι →₀ ℕ}
    (hg : ∀ δ, m.toSyn δ < m.toSyn γ → MvPowerSeries.coeff δ g = 0)
    (hh : ∀ δ, m.toSyn δ < m.toSyn β → MvPowerSeries.coeff δ h = 0) :
    (∀ δ, m.toSyn δ < m.toSyn (γ + β) → MvPowerSeries.coeff δ (g * h) = 0) ∧
      MvPowerSeries.coeff (γ + β) (g * h) = MvPowerSeries.coeff γ g * MvPowerSeries.coeff β h := by
  classical
  constructor
  · intro δ hδ
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases lt_or_ge (m.toSyn p.1) (m.toSyn γ) with h1 | h1
    · rw [hg _ h1, zero_mul]
    rcases lt_or_ge (m.toSyn p.2) (m.toSyn β) with h2 | h2
    · rw [hh _ h2, mul_zero]
    exfalso
    have : m.toSyn (γ + β) ≤ m.toSyn δ := by
      rw [← hp, map_add, map_add]; exact add_le_add h1 h2
    exact absurd hδ (not_lt.2 this)
  · rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_single (γ, β) ?_ ?_
    · intro p hp w713276
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rcases lt_or_ge (m.toSyn p.1) (m.toSyn γ) with h1 | h1
      · rw [hg _ h1, zero_mul]
      rcases lt_or_ge (m.toSyn p.2) (m.toSyn β) with h2 | h2
      · rw [hh _ h2, mul_zero]
      exfalso
      have hs : m.toSyn p.1 + m.toSyn p.2 = m.toSyn γ + m.toSyn β := by
        rw [← map_add, ← map_add, hp]
      rcases h1.lt_or_eq with h1 | h1
      · have := add_lt_add_of_lt_of_le h1 h2
        rw [hs] at this
        exact lt_irrefl _ this
      · have w860464 : p.1 = γ := (m.toSyn.injective h1).symm
        have h2' : p.2 = β := by
          rw [w860464] at hp
          exact add_left_cancel hp
        exact w713276 (Prod.ext w860464 h2')
    · intro hn
      exact (hn (by rw [Finset.HasAntidiagonal.mem_antidiagonal])).elim

theorem w666790 (m : MonomialOrder ι) {c q : MvPowerSeries ι K} {γ β : ι →₀ ℕ}
    (hc : ∀ δ, m.toSyn δ < m.toSyn γ → MvPowerSeries.coeff δ c = 0)
    (hq : ∀ δ, m.toSyn δ < m.toSyn β → MvPowerSeries.coeff δ q = 0) (n : ℕ) :
    (∀ δ, m.toSyn δ < m.toSyn (γ + n • β) → MvPowerSeries.coeff δ (c * q ^ n) = 0) ∧
      MvPowerSeries.coeff (γ + n • β) (c * q ^ n) =
        MvPowerSeries.coeff γ c * MvPowerSeries.coeff β q ^ n := by
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    have e : γ + (n + 1) • β = (γ + n • β) + β := by rw [succ_nsmul, add_assoc]
    rw [e]
    have := w948534 m ih.1 hq
    rw [ih.2] at this
    simpa only [pow_succ, mul_assoc] using this

theorem w973030 [Fintype ι] (r : ℝ) (c f : MvPowerSeries ι K) (hc : c ≠ 0)
    (h : ∀ n α, w553789 v (MvPowerSeries.coeff α (c * f ^ n)) (-r * α.degree)) (α) :
    w553789 v (MvPowerSeries.coeff α f) (-r * α.degree) := by
  classical
  by_contra w373821
  obtain ⟨_⟩ : Nonempty (LinearOrder ι) :=
    ⟨LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective⟩
  let m : MonomialOrder ι := MonomialOrder.degLex
  obtain ⟨s, hs, w421318⟩ := WellFounded.has_min wellFounded_lt
    {s : m.syn | MvPowerSeries.coeff (m.toSyn.symm s) c ≠ 0} (by
      obtain ⟨a, ha⟩ := (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero c).1 hc
      refine ⟨m.toSyn a, ?_⟩
      rw [Set.mem_ofPred_eq, AddEquiv.symm_apply_apply]
      exact ha)
  obtain ⟨t, ht, htmin⟩ := WellFounded.has_min wellFounded_lt
    {t : m.syn | ¬ w553789 v (MvPowerSeries.coeff (m.toSyn.symm t) f)
      (-r * (m.toSyn.symm t).degree)} (by
      refine ⟨m.toSyn α, ?_⟩
      rw [Set.mem_ofPred_eq, AddEquiv.symm_apply_apply]
      exact w373821)
  rw [Set.mem_ofPred_eq] at hs ht
  have w615323 : ∀ δ, m.toSyn δ < m.toSyn (m.toSyn.symm s) → MvPowerSeries.coeff δ c = 0 := by
    intro δ hδ
    rw [AddEquiv.apply_symm_apply] at hδ
    by_contra w713276
    refine w421318 (m.toSyn δ) ?_ hδ
    rw [Set.mem_ofPred_eq, AddEquiv.symm_apply_apply]
    exact w713276
  have w926297 : ∀ δ, m.toSyn δ < t → w553789 v (MvPowerSeries.coeff δ f) (-r * δ.degree) := by
    intro δ hδ
    by_contra w713276
    refine htmin (m.toSyn δ) ?_ hδ
    rw [Set.mem_ofPred_eq, AddEquiv.symm_apply_apply]
    exact w713276
  let q : MvPowerSeries ι K := fun δ => if m.toSyn δ < t then 0 else MvPowerSeries.coeff δ f
  have hqc : ∀ δ, MvPowerSeries.coeff δ q =
      if m.toSyn δ < t then 0 else MvPowerSeries.coeff δ f := fun δ => by
    rw [MvPowerSeries.coeff_apply]
  have hp : ∀ δ, w553789 v (MvPowerSeries.coeff δ (f - q)) (-r * δ.degree) := by
    intro δ
    rw [map_sub, hqc]
    split_ifs with hδ
    · rw [sub_zero]; exact w926297 δ hδ
    · rw [sub_self]; exact Or.inl rfl
  have w173639 : ∀ n δ, w553789 v (MvPowerSeries.coeff δ (c * q ^ n)) (-r * δ.degree) := by
    intro n δ
    have := w460651 r h hp n 0 δ
    rwa [pow_zero, mul_one, sub_sub_cancel] at this
  have w744670 : ∀ δ, m.toSyn δ < m.toSyn (m.toSyn.symm t) → MvPowerSeries.coeff δ q = 0 := by
    intro δ hδ
    rw [AddEquiv.apply_symm_apply] at hδ
    rw [hqc, if_pos hδ]
  have hqf : MvPowerSeries.coeff (m.toSyn.symm t) q = MvPowerSeries.coeff (m.toSyn.symm t) f := by
    rw [hqc, AddEquiv.apply_symm_apply, if_neg (lt_irrefl t)]
  have w029106 : MvPowerSeries.coeff (m.toSyn.symm t) f ≠ 0 := fun e => ht (Or.inl e)
  have hlt : (v.v121985 (MvPowerSeries.coeff (m.toSyn.symm t) f) : ℝ) <
      -r * (m.toSyn.symm t).degree := by
    by_contra hle
    exact ht (Or.inr (not_lt.1 hle))
  have key : ∀ n : ℕ, -r * (((m.toSyn.symm s).degree : ℝ) + n * (m.toSyn.symm t).degree) ≤
      (v.v121985 (MvPowerSeries.coeff (m.toSyn.symm s) c) : ℝ) +
        n * v.v121985 (MvPowerSeries.coeff (m.toSyn.symm t) f) := by
    intro n
    have h1 := w173639 n (m.toSyn.symm s + n • m.toSyn.symm t)
    rw [(w666790 m w615323 w744670 n).2, hqf] at h1
    have h2 := h1.resolve_left (mul_ne_zero hs (pow_ne_zero n w029106))
    rw [v.v232594 hs (pow_ne_zero n w029106), v.v182947, map_add, map_nsmul, smul_eq_mul] at h2
    push_cast at h2
    exact h2
  obtain ⟨n, hn⟩ := exists_nat_gt
    (((v.v121985 (MvPowerSeries.coeff (m.toSyn.symm s) c) : ℝ) + r * (m.toSyn.symm s).degree) /
      (-r * (m.toSyn.symm t).degree - v.v121985 (MvPowerSeries.coeff (m.toSyn.symm t) f)))
  rw [div_lt_iff₀ (by linarith)] at hn
  have := key n
  nlinarith
theorem w145217 (v : w877358 k K) (α : ι →₀ ℕ) :
    ((α.prod fun _ n => n.factorial : ℕ) : K) ≠ 0 ∧ v.v121985 ((α.prod fun _ n => n.factorial : ℕ) : K) = 0 := by
  have h : ((α.prod fun _ n => n.factorial : ℕ) : K) =
      algebraMap k K ((α.prod fun _ n => n.factorial : ℕ) : k) :=
    (map_natCast (algebraMap k K) _).symm
  refine ⟨?_, by rw [h, v.w621130]⟩
  rw [h]
  refine (map_ne_zero _).2 (Nat.cast_ne_zero.2 ?_)
  unfold Finsupp.prod
  exact (Finset.prod_pos fun i _ => Nat.factorial_pos _).ne'

theorem w854502 (α : ι →₀ ℕ) : (α.toMultiset.toList.length : ℝ) = (α.degree : ℝ) := by
  rw [Multiset.length_toList, Finsupp.card_toMultiset]
  rfl

theorem w332338 (v : w877358 k K) (n x : K) (t : ℝ) (hn : n ≠ 0) (ho : v.v121985 n = 0) :
    w553789 v (n * x) t ↔ w553789 v x t := by
  by_cases hx : x = 0
  · simp [w553789, hx]
  · simp [w553789, hx, hn, v.v232594 hn hx, ho]

theorem w964421 [Fintype ι] (v : w877358 k K) (D : ι → Derivation k K K) (r : ℝ) (hD : w469112 D)
    (T : K →+* MvPowerSeries ι K)
    (hT : ∀ g α, ((α.prod fun _ n => n.factorial : ℕ) : K) * MvPowerSeries.coeff α (T g) =
      w107538 D α.toMultiset.toList g)
    (x : K) : w022940 v D r 0 x ↔ ∀ α, w553789 v (MvPowerSeries.coeff α (T x)) (-r * α.degree) := by
  constructor
  · intro h α
    obtain ⟨h1, h2⟩ := w145217 v α
    rw [← w332338 v _ _ _ h1 h2, hT]
    have := h α.toMultiset.toList
    rw [w854502] at this
    simpa using this
  · intro h l
    classical
    have hp : l.Perm (Multiset.toFinsupp (l : Multiset ι)).toMultiset.toList := by
      rw [← Multiset.coe_eq_coe, Multiset.coe_toList, Multiset.toFinsupp_toMultiset]
    have hl : (l.length : ℝ) = (Multiset.toFinsupp (l : Multiset ι)).degree := by
      rw [hp.length_eq, w854502]
    obtain ⟨h1, h2⟩ := w145217 v (Multiset.toFinsupp (l : Multiset ι))
    rw [w168873 hD hp, ← hT, w332338 v _ _ _ h1 h2, hl]
    simpa using h (Multiset.toFinsupp (l : Multiset ι))

theorem w852278 (A : Subalgebra k K) (g : K) (hg : IsIntegral A g) (b : K) (hb : b ∈ A)
    (hbg : b * g ∈ A) : ∃ N : ℕ, ∀ n : ℕ, b ^ N * g ^ n ∈ A := by
  obtain ⟨p, hp, hpg⟩ := hg
  refine ⟨p.natDegree, fun n => ?_⟩
  have hp1 : p ≠ 1 := by
    rintro rfl
    simp at hpg
  have hq := Polynomial.aeval_modByMonic_eq_self_of_root (p := (Polynomial.X : Polynomial A) ^ n) (q := p) (x := g)
    (by rwa [Polynomial.aeval_def])
  have hd := Polynomial.natDegree_modByMonic_lt ((Polynomial.X : Polynomial A) ^ n) hp hp1
  rw [Polynomial.aeval_eq_sum_range' hd, map_pow, Polynomial.aeval_X] at hq
  rw [← hq, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun i hi => ?_
  have hi' : i ≤ p.natDegree := (Finset.mem_range.1 hi).le
  rw [Subalgebra.smul_def, smul_eq_mul, ← pow_sub_mul_pow b hi']
  have e : b ^ (p.natDegree - i) * b ^ i * (((Polynomial.modByMonic (Polynomial.X ^ n) p).coeff i : A) * g ^ i) =
      ((Polynomial.modByMonic (Polynomial.X ^ n) p).coeff i : A) * (b ^ (p.natDegree - i) * (b * g) ^ i) := by
    ring
  rw [e]
  exact Subalgebra.mul_mem _ (Subtype.mem _) (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hb _)
    (Subalgebra.pow_mem _ hbg _))

theorem w022940.v847335 [Fintype ι] (hD : w469112 D) (A : Subalgebra k K) (hA : ∀ a ∈ A, w022940 v D r 0 a) (hg : IsIntegral A g)
    (hb : ∃ b ∈ A, b ≠ 0 ∧ b * g ∈ A) : w022940 v D r 0 g := by
  obtain ⟨T, hT⟩ := w813070 hD
  obtain ⟨b, w203463, w055743, hbg⟩ := hb
  obtain ⟨N, hN⟩ := w852278 A g hg b w203463 hbg
  rw [w964421 v D r hD T hT]
  refine w973030 r (T (b ^ N)) (T g) ((map_ne_zero T).2 (pow_ne_zero _ w055743)) (fun n α => ?_)
  rw [← map_pow, ← map_mul]
  exact (w964421 v D r hD T hT _).1 (hA _ (hN n)) α
theorem w849373 (v : w877358 k K) (y : K) (x x' : ℝ) (h : w553789 v y x) (hx : x' ≤ x) :
    w553789 v y x' := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (le_trans hx h)

theorem w541854 (v : w877358 k K) (c : k) (hc : c ≠ 0) (y : K) (x : ℝ) :
    w553789 v (algebraMap k K c * y) x ↔ w553789 v y x := by
  have hc' : algebraMap k K c ≠ 0 := by simpa using hc
  by_cases hy : y = 0
  · simp [w553789, hy]
  · simp only [w553789, mul_eq_zero, hc', hy, false_or, v.v232594 hc' hy, w877358.w621130, zero_add]

theorem w319317 (α : ι →₀ ℕ) : (α.toMultiset.toList.length : ℝ) = (α.degree : ℝ) := by
  rw [Multiset.length_toList, Finsupp.card_toMultiset]
  rfl

theorem w767311 (α : ι →₀ ℕ) :
    ((α.prod fun _ n => n.factorial : ℕ) : K) = algebraMap k K ((α.prod fun _ n => n.factorial : ℕ) : k) ∧
      ((α.prod fun _ n => n.factorial : ℕ) : k) ≠ 0 := by
  refine ⟨(map_natCast (algebraMap k K) _).symm, ?_⟩
  rw [Nat.cast_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _

theorem w178400 (v : w877358 k K) (D : ι → Derivation k K K) (r C : ℝ)
    (T : K →+* MvPowerSeries ι K)
    (hT : ∀ g α, ((α.prod fun _ n => n.factorial : ℕ) : K) * MvPowerSeries.coeff α (T g) =
      w107538 D α.toMultiset.toList g)
    (x : K) (hx : w022940 v D r C x) (α : ι →₀ ℕ) :
    w553789 v (MvPowerSeries.coeff α (T x)) (-C - r * α.degree) := by
  obtain ⟨h1, h2⟩ := w767311 (k := k) (K := K) α
  have := hx α.toMultiset.toList
  rw [← hT, h1, w541854 v _ h2, w319317] at this
  exact this

theorem w334265 (v : w877358 k K) (D : ι → Derivation k K K) (r : ℝ) (hD : w469112 D)
    (T : K →+* MvPowerSeries ι K)
    (hT : ∀ g α, ((α.prod fun _ n => n.factorial : ℕ) : K) * MvPowerSeries.coeff α (T g) =
      w107538 D α.toMultiset.toList g)
    (g : K) (h : ∀ α : ι →₀ ℕ, w553789 v (MvPowerSeries.coeff α (T g)) (-r * α.degree)) : w022940 v D r 0 g := by
  classical
  intro l
  set α : ι →₀ ℕ := Multiset.toFinsupp (l : Multiset ι) with hα
  have hm : α.toMultiset = (l : Multiset ι) := Multiset.toFinsupp_toMultiset _
  have hp : α.toMultiset.toList.Perm l := by
    rw [← Multiset.coe_eq_coe, Multiset.coe_toList, hm]
  have hlen : (l.length : ℝ) = (α.degree : ℝ) := by
    rw [← w319317, hp.length_eq]
  rw [← w168873 hD hp, ← hT, (w767311 (k := k) (K := K) α).1,
    w541854 v _ (w767311 (k := k) (K := K) α).2, hlen]
  simpa using h α

theorem w219342 (v : w877358 k K) (D : ι → Derivation k K K) (r : ℝ) [Fintype ι] (g : K) (s₀ : ℕ)
    (h : ∀ l : List ι, s₀ ≤ l.length → w553789 v (w955610.w107538 D l g) (-r * l.length)) :
    ∃ C : ℝ, 0 ≤ C ∧ w022940 v D r C g := by
  obtain ⟨M, hM⟩ := ((List.finite_length_lt ι s₀).image
    (fun l : List ι => -(v.v121985 (w107538 D l g) : ℝ) - r * l.length)).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun l => ?_⟩
  rcases lt_or_ge l.length s₀ with hl | hl
  · by_cases h0 : w107538 D l g = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      have := hM ⟨l, hl, rfl⟩
      have := le_max_left M 0
      linarith
  · exact w849373 v _ _ _ (h l hl) (by linarith [le_max_right M 0])

theorem w872636 (v : w877358 k K) (D : ι → Derivation k K K) (r : ℝ) (A : Subalgebra k K)
    (hA : ∀ a ∈ A, w022940 v D r 0 a) (g : K) (hg : IsIntegral A g) (C : ℝ) (hC : 0 ≤ C)
    (w822889 : w022940 v D r C g) : ∃ C' : ℝ, ∀ n : ℕ, w022940 v D r C' (g ^ n) := by
  obtain ⟨p, w527694, hp⟩ := hg
  have hp' : Polynomial.aeval g p = 0 := by rwa [Polynomial.aeval_def]
  have hj : ∀ j : ℕ, w022940 v D r (j * C) (g ^ j) := by
    intro j
    induction j with
    | zero => simpa using hA 1 A.one_mem
    | succ j ih =>
      rw [pow_succ]
      have := ih.mul w822889
      rwa [Nat.cast_succ, add_mul, one_mul]
  refine ⟨p.natDegree * C, fun n => ?_⟩
  have e : g ^ n = Polynomial.aeval g ((Polynomial.X ^ n) %ₘ p) := by
    simp [Polynomial.modByMonic_eq_sub_mul_div _ p, hp']
  rw [e, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ w527694))]
  refine Finset.sum_induction _ (w022940 v D r (p.natDegree * C)) (fun a b ha hb => ha.add hb)
    ((hA 0 A.zero_mem).mono le_rfl (by positivity)) (fun j hj' => ?_)
  have w061180 : (j : ℝ) ≤ p.natDegree := by
    exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj')
  rw [Algebra.smul_def]
  have := (hA _ ((Polynomial.X ^ n %ₘ p).coeff j).2).mul (hj j)
  exact this.mono le_rfl (by nlinarith)

theorem w022940.w407099 [Fintype ι] (hD : w469112 D) (A : Subalgebra k K) (hA : ∀ a ∈ A, w022940 v D r 0 a) (hg : IsIntegral A g)
    (s₀ : ℕ) (h : ∀ l : List ι, s₀ ≤ l.length → w553789 v (w955610.w107538 D l g) (-r * l.length)) : w022940 v D r 0 g := by
  obtain ⟨T, hT⟩ := w813070 hD
  obtain ⟨C, w819175, hC⟩ := w219342 v D r g s₀ h
  obtain ⟨C', hC'⟩ := w872636 v D r A hA g hg C w819175 hC
  have hw : v.w405995 ^ ⌈C'⌉₊ ≠ 0 := pow_ne_zero _ v.w366030
  apply w334265 v D r hD T hT g
  refine w973030 r (MvPowerSeries.C (v.w405995 ^ ⌈C'⌉₊)) (T g) ?_ ?_
  · intro e
    exact hw (MvPowerSeries.C_injective (by rw [e, map_zero]))
  · intro n α
    rw [← map_pow, MvPowerSeries.coeff_C_mul]
    rcases w178400 v D r C' T hT (g ^ n) (hC' n) α with h0 | h1
    · left
      rw [h0, mul_zero]
    · by_cases hy : MvPowerSeries.coeff α (T (g ^ n)) = 0
      · left
        rw [hy, mul_zero]
      · right
        rw [v.v232594 hw hy, w877358.v182947, w877358.w732602]
        have : C' ≤ (⌈C'⌉₊ : ℝ) := Nat.le_ceil _
        push_cast
        linarith
theorem w012266 (x : K) : w955610.w107538 D [] x = x := rfl

theorem w811984 (a : ι) (l : List ι) (x : K) :
    w955610.w107538 D (a :: l) x = D a (w955610.w107538 D l x) := rfl

theorem w309573 (l : List ι) (a : ι) (x : K) :
    w955610.w107538 D (l ++ [a]) x = w955610.w107538 D l (D a x) := by
  simp [w955610.w107538, List.foldr_append]

theorem w446811 (l : List ι) (x y : K) :
    w955610.w107538 D l (x + y) = w955610.w107538 D l x + w955610.w107538 D l y := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [w811984, w811984, w811984, ih, map_add]

theorem w508377 (l : List ι) (x : K) : w955610.w107538 D l (-x) = -w955610.w107538 D l x := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [w811984, w811984, ih, map_neg]

theorem w746202 (l : List ι) : w955610.w107538 D l (0 : K) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [w811984, ih, map_zero]

theorem w595669 (a : ι) (l : List ι) (x : k) :
    w955610.w107538 D (a :: l) (algebraMap k K x) = 0 := by
  induction l generalizing a with
  | nil => rw [w811984, w012266]; exact (D a).map_algebraMap x
  | cons b l ih => rw [w811984, ih, map_zero]

theorem w150245 (x : K) (t : ℝ) : w553789 v x t ↔ v.w961495 x ⌈t⌉ := by
  rw [v.w520643, w553789, Int.ceil_le]

theorem w638622 {x y : K} {t : ℝ} (hx : w553789 v x t) (hy : w553789 v y t) : w553789 v (x + y) t := by
  rw [w150245] at *; exact hx.add hy

theorem w226586 {x : K} {t : ℝ} (hx : w553789 v x t) : w553789 v (-x) t := by
  rw [w150245] at *; exact hx.v480196

theorem w319524 {x y : K} {t t' : ℝ} (hx : w553789 v x t) (hy : w553789 v y t') :
    w553789 v (x * y) (t + t') := by
  rw [w150245] at *; exact (hx.mul hy).mono (Int.ceil_add_le t t')

theorem w243648 {x : K} {t t' : ℝ} (h : w553789 v x t) (ht : t' ≤ t) : w553789 v x t' := by
  rw [w150245] at *; exact h.mono (Int.ceil_mono ht)

theorem w619991 {x : K} {t : ℝ} (h : v.w961495 x 0) (ht : t ≤ 0) : w553789 v x t :=
  w243648 (by rw [w150245, Int.ceil_zero]; exact h) ht

theorem w329550 {x y : K} {t : ℝ} (hx : x ≠ 0) (h : w553789 v (x * y) t) :
    w553789 v y (t - v.v121985 x) := by
  rcases eq_or_ne y 0 with hy | hy
  · exact Or.inl hy
  rcases h with h | h
  · exact absurd h (mul_ne_zero hx hy)
  · right; rw [v.v232594 hx hy] at h; push_cast at h; linarith

theorem w594612 {m n : ℕ} {s c : ℝ} {x : K} (hmn : m ≤ n)
    (h : ∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l x) (-c - s * l.length)) :
    ∀ l : List ι, l.length ≤ m → w553789 v (w955610.w107538 D l x) (-c - s * l.length) :=
  fun l hl => h l (hl.trans hmn)

theorem w949968 {n : ℕ} {s c c' : ℝ} {x : K} (hc : c ≤ c')
    (h : ∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l x) (-c - s * l.length)) :
    ∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l x) (-c' - s * l.length) :=
  fun l hl => w243648 (h l hl) (by linarith)

theorem w821398 {n : ℕ} {s c : ℝ} :
    ∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l (0 : K)) (-c - s * l.length) :=
  fun l _ => Or.inl (w746202 l)

theorem w367065 {n : ℕ} {s c : ℝ} {x y : K}
    (hx : ∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l x) (-c - s * l.length))
    (hy : ∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l y) (-c - s * l.length)) :
    ∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l (x + y)) (-c - s * l.length) := fun l hl => by
  rw [w446811]; exact w638622 (hx l hl) (hy l hl)

theorem w115955 {n : ℕ} {s c : ℝ} {x y : K}
    (hx : ∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l x) (-c - s * l.length))
    (hy : ∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l y) (-c - s * l.length)) :
    ∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l (x - y)) (-c - s * l.length) := fun l hl => by
  rw [sub_eq_add_neg, w446811, w508377]
  exact w638622 (hx l hl) (w226586 (hy l hl))

theorem w595209 {α : Type} {n : ℕ} {s c : ℝ} (S : Finset α) (f : α → K)
    (h : ∀ j ∈ S, ∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l (f j)) (-c - s * l.length)) :
    ∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l (∑ j ∈ S, f j)) (-c - s * l.length) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using w821398
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact w367065 (h j (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem w145361 {s c : ℝ} {x : K} :
    (∀ l : List ι, l.length ≤ 0 → w553789 v (w955610.w107538 D l x) (-c - s * l.length)) ↔ w553789 v x (-c) := by
  constructor
  · intro h; simpa [w012266] using h [] (le_refl _)
  · intro h l hl
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)
    simpa [w012266] using h

theorem w070512 {n : ℕ} {s c : ℝ} {x : K} :
    (∀ l : List ι, l.length ≤ n + 1 → w553789 v (w955610.w107538 D l x) (-c - s * l.length)) ↔
      w553789 v x (-c) ∧ ∀ a, ∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l (D a x)) (-(c + s) - s * l.length) := by
  constructor
  · intro h
    refine ⟨by simpa [w012266] using h [] (Nat.zero_le _), fun a l hl => ?_⟩
    have := h (l ++ [a]) (by simp; omega)
    rw [w309573] at this
    refine w243648 this (le_of_eq ?_)
    push_cast [List.length_append, List.length_singleton]; ring
  · rintro ⟨h0, h1⟩ l hl
    rcases List.eq_nil_or_concat' l with rfl | ⟨L, b, rfl⟩
    · simpa [w012266] using h0
    · rw [w309573]
      have := h1 b L (by simp at hl; omega)
      refine w243648 this (le_of_eq ?_)
      push_cast [List.length_append, List.length_singleton]; ring

theorem w805914 (n : ℕ) : ∀ {s c c' : ℝ} {x y : K},
    (∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l x) (-c - s * l.length)) →
    (∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l y) (-c' - s * l.length)) →
    ∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l (x * y)) (-(c + c') - s * l.length) := by
  induction n with
  | zero =>
    intro s c c' x y hx hy
    rw [w145361] at *
    exact w243648 (w319524 hx hy) (le_of_eq (by ring))
  | succ n ih =>
    intro s c c' x y hx hy
    have hx' := w070512.1 hx
    have hy' := w070512.1 hy
    refine w070512.2 ⟨w243648 (w319524 hx'.1 hy'.1)
      (le_of_eq (by ring)), fun a => ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact w367065
      (w949968 (le_of_eq (by ring)) (ih (w594612 (Nat.le_succ n) hx) (hy'.2 a)))
      (w949968 (le_of_eq (by ring)) (ih (w594612 (Nat.le_succ n) hy) (hx'.2 a)))

theorem w445237 {n : ℕ} {s e : ℝ} {x y : K}
    (hx : (∀ l : List ι, l.length ≤ n + 1 → w553789 v (w955610.w107538 D l x) (-0 - s * l.length)) ∧
      ∀ a, ∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l (D a x)) (-(s - e) - s * l.length))
    (hy : (∀ l : List ι, l.length ≤ n + 1 → w553789 v (w955610.w107538 D l y) (-0 - s * l.length)) ∧
      ∀ a, ∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l (D a y)) (-(s - e) - s * l.length)) :
    (∀ l : List ι, l.length ≤ n + 1 → w553789 v (w955610.w107538 D l (x * y)) (-0 - s * l.length)) ∧
      ∀ a, ∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l (D a (x * y))) (-(s - e) - s * l.length) := by
  refine ⟨w949968 (le_of_eq (by ring)) (w805914 _ hx.1 hy.1), fun a => ?_⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact w367065
    (w949968 (le_of_eq (by ring))
      (w805914 _ (w594612 (Nat.le_succ n) hx.1) (hy.2 a)))
    (w949968 (le_of_eq (by ring))
      (w805914 _ (w594612 (Nat.le_succ n) hy.1) (hx.2 a)))

theorem w349482 {σ : Type} {n : ℕ} {s e : ℝ} {w : σ → K} (he : 0 ≤ e) (hw : ∀ i, v.w961495 (w i) 0)
    (hQ : ∀ i a, ∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l (D a (w i))) (-(s - e) - s * l.length))
    (Q : MvPolynomial σ k) :
    (∀ l : List ι, l.length ≤ n + 1 → w553789 v (w955610.w107538 D l (aeval w Q)) (-0 - s * l.length)) ∧
      ∀ a, ∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l (D a (aeval w Q))) (-(s - e) - s * l.length) := by
  induction Q using MvPolynomial.induction_on with
  | C c0 =>
    rw [aeval_C]
    refine ⟨fun l hl => ?_, fun a => by rw [Derivation.map_algebraMap]; exact w821398⟩
    rcases l with _ | ⟨b, l⟩
    · rw [w012266]; exact w619991 (v.w133803 c0) (by simp)
    · rw [w595669]; exact Or.inl rfl
  | add p q hp hq =>
    rw [map_add]
    exact ⟨w367065 hp.1 hq.1, fun a => by rw [map_add]; exact w367065 (hp.2 a) (hq.2 a)⟩
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    refine w445237 hp ⟨w070512.2 ⟨w619991 (hw i) (by norm_num),
      fun a => w949968 (by linarith) (hQ i a)⟩, hQ i⟩

theorem w467376 {m : ℕ} {s : ℝ} {H : K} (w152520 : H ≠ 0)
    (hH : ∀ b, ∀ l : List ι, l.length ≤ m → w553789 v (w955610.w107538 D l (D b H)) (-(s - v.v121985 H) - s * l.length)) :
    ∀ j, j ≤ m + 1 → ∀ (c : ℝ) (z : K),
      (∀ l : List ι, l.length ≤ j → w553789 v (w955610.w107538 D l (H * z)) (-c - s * l.length)) →
      ∀ l : List ι, l.length ≤ j → w553789 v (w955610.w107538 D l z) (-(c + v.v121985 H) - s * l.length) := by
  intro j
  induction j with
  | zero =>
    intro _ c z h
    rw [w145361] at h ⊢
    exact w243648 (w329550 w152520 h) (le_of_eq (by ring))
  | succ j ih =>
    intro hj c z h
    have hz := ih (by omega) c z (w594612 (Nat.le_succ j) h)
    have h' := w070512.1 h
    refine w070512.2 ⟨w243648 (w329550 w152520 h'.1)
      (le_of_eq (by ring)), fun b => ?_⟩
    have hd : H * D b z = D b (H * z) - z * D b H := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have h2 : ∀ l : List ι, l.length ≤ j → w553789 v (w955610.w107538 D l (H * D b z)) (-(c + s) - s * l.length) := by
      rw [hd]
      exact w115955 (h'.2 b) (w949968 (le_of_eq (by ring))
        (w805914 _ hz (w594612 (by omega) (hH b))))
    exact w949968 (le_of_eq (by ring)) (ih (by omega) (c + s) (D b z) h2)

theorem w522811 {σ : Type} [Fintype σ] {n : ℕ} {s : ℝ} (r₀ : ℝ) (hs : r₀ ≤ s) (y f : σ → K)
    (hy : ∀ j, w022940 v D r₀ 0 (y j))
    (hf : ∀ j, ∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l (f j)) (-0 - s * l.length)) (a : ι) :
    ∀ l : List ι, l.length ≤ n → w553789 v (w955610.w107538 D l (∑ j, f j * D a (y j))) (-r₀ - s * l.length) := by
  refine w595209 _ _ fun j _ => w949968 (le_of_eq (by ring))
    (w805914 _ (hf j) (fun l _ => ?_))
  have := hy j (l ++ [a])
  rw [w309573] at this
  refine w243648 this ?_
  have hL : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  push_cast [List.length_append, List.length_singleton]
  nlinarith

theorem w022940.w053241 {σ : Type} [Fintype σ] (w y : σ → K) (h : MvPolynomial σ k) (N : Matrix σ σ (MvPolynomial σ k))
    (h0 : aeval w h ≠ 0) (hw : ∀ i, v.w961495 (w i) 0) (hr : 0 ≤ r) (hy : ∀ i, w022940 v D r 0 (y i))
    (he : ∀ a i, aeval w h * D a (w i) = ∑ j, aeval w (N i j) * D a (y j)) (i) :
    w022940 v D (r + 2 * v.v121985 (aeval w h)) 0 (w i) := by
  have w152520 : aeval w h ≠ 0 := h0
  have he0 : (0 : ℝ) ≤ v.v121985 (aeval w h) := by
    have := w877358.w961495.aeval hw h
    rw [v.v364476 h0] at this
    exact_mod_cast this
  obtain ⟨e, w768611⟩ : ∃ e : ℝ, e = v.v121985 (aeval w h) := ⟨_, rfl⟩
  rw [← w768611] at he0 ⊢
  have key : ∀ n, ∀ j a, ∀ l : List ι, l.length ≤ n →
      w553789 v (w955610.w107538 D l (D a (w j))) (-((r + 2 * e) - e) - (r + 2 * e) * l.length) := by
    intro n
    induction n with
    | zero =>
      intro j a
      rw [w145361]
      have hR := w522811 (n := 0) (s := r + 2 * e) r (by linarith) y (fun i' => aeval w (N j i')) hy
        (fun i' => w145361.2 (w619991 (w877358.w961495.aeval hw _) (by norm_num))) a
      rw [← he a j, w145361] at hR
      refine w243648 (w329550 h0 hR) (le_of_eq ?_)
      rw [← w768611]; ring
    | succ n ih =>
      intro j a
      have G := fun Q => w349482 (s := r + 2 * e) (e := e) he0 hw ih Q
      have hH : ∀ b, ∀ l : List ι, l.length ≤ n →
          w553789 v (w955610.w107538 D l (D b (aeval w h))) (-((r + 2 * e) - v.v121985 (aeval w h)) - (r + 2 * e) * l.length) := by
        rw [← w768611]; exact (G h).2
      have hR := w522811 (n := n + 1) (s := r + 2 * e) r (by linarith) y (fun i' => aeval w (N j i')) hy
        (fun i' => (G (N j i')).1) a
      rw [← he a j] at hR
      have := w467376 h0 hH (n + 1) le_rfl r (D a (w j)) hR
      rw [← w768611] at this
      exact w949968 (le_of_eq (by ring)) this
  intro l
  have := (w070512 (n := l.length) (s := r + 2 * e) (c := 0)).2
    ⟨w619991 (hw i) (by norm_num), fun a => w949968 (by linarith) (key l.length i a)⟩
  exact this l (Nat.le_succ _)
end

def v511422 (D : Fin τ → Derivation k K K) (s : Fin τ → K) : K := (Matrix.of fun a b => D a (s b)).det
theorem w616497 (D : ι → Derivation k K K) (l : List ι) (x : K) : w107538 D l (-x) = -w107538 D l x := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [w107538, List.foldr_cons] at ih ⊢; rw [ih, map_neg]

theorem w777621 (D : ι → Derivation k K K) (l : List ι) : w107538 D l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [w107538, List.foldr_cons] at ih ⊢; rw [ih, map_zero]

theorem w719234 (D : ι → Derivation k K K) (a : ι) (l : List ι) : w107538 D (a :: l) 1 = 0 := by
  induction l generalizing a with
  | nil => simp [w107538]
  | cons b l ih =>
    have h := ih b
    simp only [w107538, List.foldr_cons] at h ⊢
    rw [h, map_zero]

theorem w283031 (v : w877358 k K) (D : ι → Derivation k K K) (r : ℝ) {c c' : ℝ} {x : K}
    (h : w022940 v D r c x) (e : c = c') : w022940 v D r c' x := e ▸ h

theorem w461210 (v : w877358 k K) (D : ι → Derivation k K K) (r c : ℝ) {x : K}
    (h : w022940 v D r c x) : w022940 v D r c (-x) := by
  intro l
  rw [w616497]
  rcases h l with h | h
  · left; rw [h, neg_zero]
  · right; rwa [w877358.v755959]

theorem w136283 (v : w877358 k K) (D : ι → Derivation k K K) (r c : ℝ) : w022940 v D r c 0 := by
  intro l; left; exact w777621 D l

theorem w778492 (v : w877358 k K) (D : ι → Derivation k K K) (r : ℝ) : w022940 v D r 0 1 := by
  intro l
  cases l with
  | nil => right; simp [w107538]
  | cons a l => left; exact w719234 D a l

theorem w263890 (v : w877358 k K) (D : ι → Derivation k K K) (r : ℝ) {u : K}
    (hu : u = 1 ∨ u = -1) : w022940 v D r 0 u := by
  rcases hu with rfl | rfl
  · exact w778492 v D r
  · exact w461210 v D r 0 (w778492 v D r)

theorem w318421 (v : w877358 k K) (D : ι → Derivation k K K) (r c : ℝ) {x y : K}
    (hx : w022940 v D r c x) (hy : w022940 v D r c y) : w022940 v D r c (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add (w461210 v D r c hy)

theorem w460642 (v : w877358 k K) (D : ι → Derivation k K K) (r c : ℝ) {x : K}
    (h : w022940 v D r c x) (n : ℕ) : w022940 v D r c ((n : K) * x) := by
  induction n with
  | zero => simpa using w136283 v D r c
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul]; exact ih.add h

theorem w263050 {α : Type} (v : w877358 k K) (D : ι → Derivation k K K) (r c : ℝ) (s : Finset α)
    (f : α → K) (h : ∀ i ∈ s, w022940 v D r c (f i)) : w022940 v D r c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w136283 v D r c
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem w384942 {α : Type} (v : w877358 k K) (D : ι → Derivation k K K) (r : ℝ) (c : α → ℝ)
    (s : Finset α) (f : α → K) (h : ∀ i ∈ s, w022940 v D r (c i) (f i)) : w022940 v D r (∑ i ∈ s, c i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w778492 v D r
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem w923877 (v : w877358 k K) (D : ι → Derivation k K K) (r c : ℝ) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (h : ∀ i j, w022940 v D r c (M i j)) : w022940 v D r (n * c) M.det := by
  rw [Matrix.det_apply']
  apply w263050
  intro σ _
  have h1 : w022940 v D r 0 ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K)) := by
    apply w263890
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
  have h2 := w384942 v D r (fun _ => c) Finset.univ (fun i => M (σ i) i) (fun i _ => h _ _)
  have h3 := h1.mul h2
  refine w283031 v D r h3 ?_
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem w037781 (v : w877358 k K) (D : ι → Derivation k K K) (r c : ℝ) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (h : ∀ i j, w022940 v D r c (M i j)) (i j : Fin n) :
    w022940 v D r ((n - 1) * c) (M.adjugate i j) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    have h1 : w022940 v D r 0 ((-1 : K) ^ (j + i : ℕ)) :=
      w263890 v D r (neg_one_pow_eq_or K _)
    have h2 := w923877 v D r c (M.submatrix j.succAbove i.succAbove) (fun a b => h _ _)
    refine w283031 v D r (h1.mul h2) ?_
    push_cast; ring

theorem w752951 (d : Derivation k K K) (x : K) (n : ℕ) : x * d (x ^ n) = n * x ^ n * d x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination x * ih

theorem w970181 {D D' : Fin τ → Derivation k K K} {s : Fin τ → K}
    (hD : ∀ a x, D a x = ∑ b, D a (s b) * D' b x) (b : Fin τ) (x : K) :
    v511422 D s * D' b x = ∑ a, (Matrix.of fun a b => D a (s b)).adjugate b a * D a x := by
  set M : Matrix (Fin τ) (Fin τ) K := Matrix.of fun a b => D a (s b)
  have w573381 : (fun a => D a x) = Matrix.mulVec M (fun b => D' b x) := by
    funext a; rw [hD a x]; rfl
  have key : Matrix.mulVec M.adjugate (fun a => D a x) = v511422 D s • (fun b => D' b x) := by
    rw [w573381, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
  have := congrFun key b
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [← this]; rfl

theorem w022940.v761929 {v : w877358 k K} {D D' : Fin τ → Derivation k K K} {s : Fin τ → K} {r : ℝ} {g : K}
    (hD : ∀ a x, D a x = ∑ b, D a (s b) * D' b x) (hs : ∀ b, w022940 v D r 0 (s b)) (hg : w022940 v D r 0 g) (l : List (Fin τ)) :
    w022940 v D r (τ * r) (v511422 D s) ∧ w022940 v D r (2 * τ * r * l.length) (v511422 D s ^ (2 * l.length) * w955610.w107538 D' l g) := by
  set M : Matrix (Fin τ) (Fin τ) K := Matrix.of fun a b => D a (s b) with w357003
  have hM : ∀ a b, w022940 v D r r (M a b) := fun a b =>
    w283031 v D r ((hs b).w107538 a) (zero_add r)
  have hj : w022940 v D r (τ * r) (v511422 D s) := w923877 v D r r M hM
  have hE : ∀ (b : Fin τ) (c : ℝ) (x : K), w022940 v D r c x → w022940 v D r (c + τ * r) (v511422 D s * D' b x) := by
    intro b c x hx
    rw [w970181 hD b x]
    apply w263050
    intro a _
    refine w283031 v D r ((w037781 v D r r M hM b a).mul (hx.w107538 a)) ?_
    ring
  refine ⟨hj, ?_⟩
  induction l with
  | nil => simpa [w955610.w107538] using hg
  | cons b l ih =>
    set y := w955610.w107538 D' l g
    set j := v511422 D s
    have hL : D' b (j ^ (2 * l.length) * y) = j ^ (2 * l.length) * D' b y + y * D' b (j ^ (2 * l.length)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hP := w752951 (D' b) j (2 * l.length)
    have w759487 : j ^ (2 * (b :: l).length) * w955610.w107538 D' (b :: l) g
        = j * (j * D' b (j ^ (2 * l.length) * y)) - ((2 * l.length : ℕ) : K) * (j ^ (2 * l.length) * y) * (j * D' b j) := by
      have e1 : w955610.w107538 D' (b :: l) g = D' b y := rfl
      rw [e1, List.length_cons, hL]
      push_cast at hP ⊢
      linear_combination (-(j * y)) * hP
    rw [w759487]
    have t1 := hj.mul (hE b _ _ ih)
    have t2 := (w460642 v D r _ ih (2 * l.length)).mul (hE b _ _ hj)
    apply w318421
    · refine w283031 v D r t1 ?_
      simp only [List.length_cons]; push_cast; ring
    · refine w283031 v D r t2 ?_
      simp only [List.length_cons]; push_cast; ring

def v778588 {r : ℕ} (V : K → K) (g : Fin r → K) : K := (Matrix.of fun a b : Fin r => V^[a] (g b)).det
theorem w552590 (V : Derivation k K K) (c x : K) (a : ℕ) :
    ∃ f : ℕ → K, f a = c ^ a * x ∧ (∀ j, a < j → f j = 0) ∧
      ∀ h : K, (⇑(c • V))^[a] (x * h) = ∑ j ∈ Finset.range (a + 1), f j * V^[j] h := by
  induction a with
  | zero =>
    refine ⟨fun j => if j = 0 then x else 0, by simp, fun j hj => by simp [Nat.pos_iff_ne_zero.mp hj], fun h => by simp⟩
  | succ a ih =>
    obtain ⟨f, w741467, hfz, hf⟩ := ih
    refine ⟨fun j => c * V (f j) + c * (if j = 0 then 0 else f (j - 1)), ?_, ?_, ?_⟩
    · simp [hfz (a + 1) (Nat.lt_succ_self a), w741467, pow_succ]
      ring
    · intro j hj
      have h1 : f j = 0 := hfz j (by omega)
      have h2 : f (j - 1) = 0 := hfz (j - 1) (by omega)
      have h3 : j ≠ 0 := by omega
      simp [h1, h2, h3]
    · intro h
      rw [Function.iterate_succ_apply', hf h, Derivation.smul_apply, smul_eq_mul, map_sum]
      simp only [Derivation.leibniz, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ (fun j => c * V (f j) * V^[j] h), hfz (a + 1) (Nat.lt_succ_self a),
        Finset.sum_range_succ' (fun j => c * (if j = 0 then 0 else f (j - 1)) * V^[j] h)]
      simp only [map_zero, mul_zero, zero_mul, add_zero, ite_true, Nat.add_sub_cancel,
        Nat.succ_ne_zero, ite_false, Function.iterate_succ_apply', Finset.mul_sum]
      rw [mul_add, add_comm, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring

theorem w570899 {r : ℕ} (V : Derivation k K K) (c x : K) (g : Fin r → K) :
    v778588 (c • V) (fun b => x * g b) = x ^ r * c ^ r.choose 2 * v778588 V g := by
  choose f w741467 hfz hf using w552590 V c x
  have hM : (Matrix.of fun a b : Fin r => (⇑(c • V))^[a] (x * g b)) =
      (Matrix.of fun a j : Fin r => f a j) * (Matrix.of fun a b : Fin r => V^[a] (g b)) := by
    ext a b
    rw [Matrix.of_apply, hf, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j => f a j * V^[j] (g b))]
    refine Finset.sum_subset (fun j hj => by have := a.isLt; simp only [Finset.mem_range] at hj ⊢; omega) fun j _ hj => ?_
    rw [hfz a j (by simpa using hj), zero_mul]
  have hL : (Matrix.of fun a j : Fin r => f a j).BlockTriangular OrderDual.toDual := by
    intro i j hij
    exact hfz i j (by simpa using hij)
  unfold v778588
  rw [hM, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hL]
  simp only [Matrix.of_apply, w741467, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) r, Finset.sum_range_id, Nat.choose_two_right]
  ring
theorem w378807 (v : w877358 k K) {r : ℕ} (x y : Fin r → K) (hx : ∀ j, v.w961495 (x j) 0)
    (hy : ∀ j, v.w961495 (y j) 0) (hxy : ∀ j, v.w961495 (x j - y j) 1) : v.w961495 (∏ j, x j - ∏ j, y j) 1 := by
  classical
  suffices H : ∀ s : Finset (Fin r), v.w961495 (∏ j ∈ s, x j - ∏ j ∈ s, y j) 1 from H _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have e : x i * ∏ j ∈ s, x j - y i * ∏ j ∈ s, y j
        = (x i - y i) * ∏ j ∈ s, x j + y i * (∏ j ∈ s, x j - ∏ j ∈ s, y j) := by ring
    rw [e]
    have h1 : v.w961495 (∏ j ∈ s, x j) 0 := by
      simpa using w877358.w961495.v227210 (s := s) (n := fun _ => (0 : ℤ)) fun j _ => hx j
    exact (((hxy i).mul h1).mono (by norm_num)).add (((hy i).mul ih).mono (by norm_num))

theorem w302379 (v : w877358 k K) {r : ℕ} (M : Matrix (Fin r) (Fin r) K) (h0 : ∀ i j, v.w961495 (M i j) 0)
    (h1 : ∀ i j, i < j → v.w961495 (M i j) 1) : v.w961495 (M.det - ∏ j, M j j) 1 := by
  classical
  rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin r)))]
  simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply, add_sub_cancel_left]
  refine w877358.w961495.v078602 fun σ hσ => ?_
  have hσ1 : σ ≠ 1 := Finset.ne_of_mem_erase hσ
  obtain ⟨j, hj⟩ : ∃ j, σ j < j := by
    by_contra hc
    push Not at hc
    apply hσ1
    have hs : ∑ j, ((σ j : Fin r) : ℕ) = ∑ j, ((j : Fin r) : ℕ) := Equiv.sum_comp σ (fun j => (j : ℕ))
    have H := (Finset.sum_eq_sum_iff_of_le
      (fun j _ => (show ((j : Fin r) : ℕ) ≤ σ j from hc j))).1 hs.symm
    exact Equiv.ext fun j => Fin.ext (H j (Finset.mem_univ _)).symm
  have hp : v.w961495 (∏ i, M (σ i) i) 1 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact ((h1 _ _ hj).mul (w877358.w961495.v227210 (s := Finset.univ.erase j) (n := fun _ => (0 : ℤ))
      fun i _ => h0 (σ i) i)).mono (by simp)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact hp
  · rw [h, Units.neg_smul, one_smul]; exact hp.v480196

theorem w311946 (v : w877358 k K) (V : Derivation k K K) (hV : ∀ g, v.w961495 g 0 → v.w961495 (V g) 0) (i : ℕ)
    (f : K) (hf : v.w961495 f 0) : v.w961495 ((⇑V)^[i] f) 0 := by
  induction i with
  | zero => simpa using hf
  | succ i ih => rw [Function.iterate_succ_apply']; exact hV _ ih

theorem w793420 (V : Derivation k K K) (u : K) (w406998 : V u = 1) (p : ℕ) (w : K) :
    V (u ^ (p + 1) * w) = u ^ p * (((p + 1 : ℕ) : K) * w + u * V w) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, w406998]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  push_cast; ring

theorem w983008 (v : w877358 k K) (V : Derivation k K K) (hV : ∀ g, v.w961495 g 0 → v.w961495 (V g) 0) (u : K)
    (hu : v.v121985 u = 1) (w406998 : V u = 1) (i : ℕ) : ∀ (m : ℕ) (w : K), v.w961495 w 0 →
    v.w961495 ((⇑V)^[i] (u ^ (m + i) * w) - ((m + i).descFactorial i : K) * (u ^ m * w)) (m + 1) := by
  have hu1 : v.w961495 u 1 := v.w520643.2 (Or.inr hu.ge)
  have w083233 : ∀ N : ℕ, v.w961495 (N : K) 0 := fun N => by simpa using v.w133803 (N : k)
  induction i with
  | zero => intro m w _; simp
  | succ i ih =>
    intro m w hw
    rw [Function.iterate_succ_apply, show m + (i + 1) = (m + i) + 1 by omega, w793420 V u w406998]
    have hw1 : v.w961495 (((m + i + 1 : ℕ) : K) * w + u * V w) 0 :=
      (((w083233 _).mul hw).mono (by simp)).add (((hu1.mul (hV w hw))).mono (by simp))
    have H := ih m _ hw1
    have e : (m + i + 1).descFactorial (i + 1) = (m + i + 1) * (m + i).descFactorial i :=
      Nat.succ_descFactorial_succ _ _
    have key : (⇑V)^[i] (u ^ (m + i) * (((m + i + 1 : ℕ) : K) * w + u * V w))
        - ((m + i + 1).descFactorial (i + 1) : K) * (u ^ m * w)
        = ((⇑V)^[i] (u ^ (m + i) * (((m + i + 1 : ℕ) : K) * w + u * V w))
          - ((m + i).descFactorial i : K) * (u ^ m * (((m + i + 1 : ℕ) : K) * w + u * V w)))
        + ((m + i).descFactorial i : K) * (u ^ (m + 1) * V w) := by
      rw [e]; push_cast; ring
    rw [key]
    refine H.add (((w083233 _).mul ((hu1.pow (m + 1)).mul (hV w hw))).mono ?_)
    push_cast; omega

theorem w875407 (v : w877358 k K) (u : K) (hu : v.v121985 u = 1) (j : ℕ) (f : K) (hf : v.w961495 f j) :
    v.w961495 (f / u ^ j) 0 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  by_cases w029106 : f = 0
  · simp [w029106]
  rw [v.v364476 (div_ne_zero w029106 (pow_ne_zero _ hu0)), v.w620740 w029106 (pow_ne_zero _ hu0), v.v182947, hu]
  rw [v.v364476 w029106] at hf
  omega

theorem w823868 (v : w877358 k K) (V : Derivation k K K) (hV : ∀ g, v.w961495 g 0 → v.w961495 (V g) 0) (u : K)
    (hu : v.v121985 u = 1) (w406998 : V u = 1) (j : ℕ) (f : K) (hf : v.w961495 f j) :
    (∀ i, v.w961495 ((⇑V)^[i] f) 0) ∧ (∀ i, i < j → v.w961495 ((⇑V)^[i] f) 1) ∧
      v.w961495 ((⇑V)^[j] f - ((j.factorial : ℕ) : K) * (f / u ^ j)) 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hu1 : v.w961495 u 1 := v.w520643.2 (Or.inr hu.ge)
  have w083233 : ∀ N : ℕ, v.w961495 (N : K) 0 := fun N => by simpa using v.w133803 (N : k)
  have hq := w875407 v u hu j f hf
  have hfq : f = u ^ j * (f / u ^ j) := by field_simp
  refine ⟨fun i => w311946 v V hV i f (hf.mono (by omega)), fun i hi => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 + i := ⟨j - i - 1, by omega⟩
    have H := w983008 v V hV u hu w406998 i (m + 1) _ hq
    rw [← hfq] at H
    have H2 : v.w961495 (((m + 1 + i).descFactorial i : K) * (u ^ (m + 1) * (f / u ^ (m + 1 + i)))) 1 :=
      ((w083233 _).mul ((hu1.pow (m + 1)).mul hq)).mono (by push_cast; omega)
    have := (H.mono (by omega : (1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) + 1)).add H2
    simpa using this
  · have H := w983008 v V hV u hu w406998 j 0 _ hq
    simp only [zero_add, pow_zero, one_mul, Nat.descFactorial_self] at H
    rw [← hfq] at H
    simpa using H

theorem w625815 (v : w877358 k K) (V : Derivation k K K) (hV : ∀ g, v.w961495 g 0 → v.w961495 (V g) 0) (u : K)
    (hu : v.v121985 u = 1) (w406998 : V u = 1) {r : ℕ} (f : Fin r → K) (hf : ∀ j : Fin r, v.w961495 (f j) ((j : ℕ) : ℤ)) :
    v.w961495 (v778588 V f - ∏ j : Fin r, (((j : ℕ).factorial : ℕ) : K) * (f j / u ^ (j : ℕ))) 1 := by
  have w083233 : ∀ N : ℕ, v.w961495 (N : K) 0 := fun N => by simpa using v.w133803 (N : k)
  have hc := fun j : Fin r => w823868 v V hV u hu w406998 j (f j) (hf j)
  have t := w302379 v (Matrix.of fun a b : Fin r => (⇑V)^[a] (f b)) (fun i j => (hc j).1 i)
    (fun i j hij => (hc j).2.1 i (Fin.lt_def.1 hij))
  have p := w378807 v (fun j => (⇑V)^[j] (f j))
    (fun j : Fin r => (((j : ℕ).factorial : ℕ) : K) * (f j / u ^ (j : ℕ))) (fun j => (hc j).1 j)
    (fun j => ((w083233 _).mul (w875407 v u hu j (f j) (hf j))).mono (by simp)) (fun j => (hc j).2.2)
  have := t.add p
  convert this using 1
  simp only [v778588, Matrix.of_apply]
  ring

theorem w599412 (v : w877358 k K) (V : Derivation k K K) (hV : ∀ g, v.w961495 g 0 → v.w961495 (V g) 0) (u : K) (hu : v.v121985 u = 1)
    (w406998 : V u = 1) {o n : ℕ} (h : Fin o → K) (h' : Fin n → K) (hh : ∀ a, h a ≠ 0 ∧ v.v121985 (h a) = a)
    (hh' : ∀ a, h' a ≠ 0 ∧ v.v121985 (h' a) = a) : v.val (v778588 V (Fin.append h fun a => u ^ o * h' a)) = 1 ∧ ∀ g, v.w961495 g o →
      v.w961495 (v778588 V (Fin.append h fun a => g * h' a) - v778588 V (Fin.append h fun a => u ^ o * h' a) * (g / u ^ o) ^ n) 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have w504469 : ∀ j : Fin (o + n), (Fin.append h fun a => u ^ o * h' a) j ≠ 0 ∧
      v.v121985 ((Fin.append h fun a => u ^ o * h' a) j) = (j : ℕ) := by
    intro j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · simp only [Fin.append_left, Fin.val_castAdd]; exact hh a
    · simp only [Fin.append_right, Fin.val_natAdd]
      obtain ⟨h1, h2⟩ := hh' a
      refine ⟨mul_ne_zero (pow_ne_zero _ hu0) h1, ?_⟩
      rw [v.v232594 (pow_ne_zero _ hu0) h1, v.v182947, hu, h2]; push_cast; ring
  have w989624 : ∀ j : Fin (o + n), v.w961495 ((Fin.append h fun a => u ^ o * h' a) j) ((j : ℕ) : ℤ) := fun j => by
    rw [v.v364476 (w504469 j).1, (w504469 j).2]
  have K1 := w625815 v V hV u hu w406998 _ w989624
  have hP : v.val (∏ j : Fin (o + n), (((j : ℕ).factorial : ℕ) : K) *
      ((Fin.append h fun a => u ^ o * h' a) j / u ^ (j : ℕ))) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    have hq : (Fin.append h fun a => u ^ o * h' a) j / u ^ (j : ℕ) ≠ 0 :=
      div_ne_zero (w504469 j).1 (pow_ne_zero _ hu0)
    have hfac : (((j : ℕ).factorial : ℕ) : K) = algebraMap k K (((j : ℕ).factorial : ℕ) : k) := by simp
    rw [map_mul, hfac, v.const _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_mul, v.v994837 hq,
      v.w620740 (w504469 j).1 (pow_ne_zero _ hu0), (w504469 j).2, v.v182947, hu]
    simp
  refine ⟨?_, fun g hg => ?_⟩
  · rw [← sub_add_cancel (v778588 V (Fin.append h fun a => u ^ o * h' a)) (∏ j : Fin (o + n),
      (((j : ℕ).factorial : ℕ) : K) * ((Fin.append h fun a => u ^ o * h' a) j / u ^ (j : ℕ))),
      Valuation.map_add_eq_of_lt_right _ (by rw [hP]; exact v.w263539.1 K1), hP]
  · have w848679 : ∀ j : Fin (o + n), v.w961495 ((Fin.append h fun a => g * h' a) j) ((j : ℕ) : ℤ) := by
      intro j
      refine Fin.addCases (fun a => ?_) (fun a => ?_) j
      · simp only [Fin.append_left, Fin.val_castAdd]
        rw [v.v364476 (hh a).1, (hh a).2]
      · simp only [Fin.append_right, Fin.val_natAdd]
        exact (hg.mul ((v.v364476 (hh' a).1).2 (hh' a).2.ge)).mono (by push_cast; omega)
    have K2 := w625815 v V hV u hu w406998 _ w848679
    have hc : v.w961495 (g / u ^ o) 0 := w875407 v u hu o g hg
    have hPG : ∏ j : Fin (o + n), (((j : ℕ).factorial : ℕ) : K) *
        ((Fin.append h fun a => g * h' a) j / u ^ (j : ℕ)) = (g / u ^ o) ^ n *
        ∏ j : Fin (o + n), (((j : ℕ).factorial : ℕ) : K) *
          ((Fin.append h fun a => u ^ o * h' a) j / u ^ (j : ℕ)) := by
      have hr : ∀ a : Fin n, (((Fin.natAdd o a : ℕ).factorial : ℕ) : K) *
          ((Fin.append h fun a => g * h' a) (Fin.natAdd o a) / u ^ (Fin.natAdd o a : ℕ)) =
          (g / u ^ o) * ((((Fin.natAdd o a : ℕ).factorial : ℕ) : K) *
          ((Fin.append h fun a => u ^ o * h' a) (Fin.natAdd o a) / u ^ (Fin.natAdd o a : ℕ))) := by
        intro a
        simp only [Fin.append_right, Fin.val_natAdd]
        field_simp
      rw [Fin.prod_univ_add, Fin.prod_univ_add, Finset.prod_congr rfl fun a _ => hr a]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.append_left]
      ring
    have e : v778588 V (Fin.append h fun a => g * h' a) - v778588 V (Fin.append h fun a => u ^ o * h' a) * (g / u ^ o) ^ n
        = (v778588 V (Fin.append h fun a => g * h' a) - ∏ j : Fin (o + n), (((j : ℕ).factorial : ℕ) : K) *
          ((Fin.append h fun a => g * h' a) j / u ^ (j : ℕ))) - (g / u ^ o) ^ n *
          (v778588 V (Fin.append h fun a => u ^ o * h' a) - ∏ j : Fin (o + n), (((j : ℕ).factorial : ℕ) : K) *
          ((Fin.append h fun a => u ^ o * h' a) j / u ^ (j : ℕ))) := by
      rw [hPG]; ring
    rw [e]
    exact K2.v121055 (((hc.pow n).mul K1).mono (by simp))

abbrev w319061 (k ι : Type) [Field k] (τ : ℕ) : Type := MvPolynomial (ι × List (Fin τ)) k
def ev (D : Fin τ → Derivation k K K) (y : ι → K) : w319061 k ι τ →ₐ[k] K := aeval fun p => w107538 D p.2 (y p.1)
def v601406 (K : Type) [Field K] [Algebra k K] (n : ℕ) (P : w319061 k ι τ) : Prop :=
  ∀ (D D' : Fin τ → Derivation k K K) (U : Matrix (Fin τ) (Fin τ) K), (∀ a x, D' a x = ∑ b, U a b * D b x) →
    ∀ y : ι → K, ev D' y P = U.det ^ n * ev D y P
def w391703 (K : Type) [Field K] [Algebra k K] (m : ι → ℕ) (n e κ : ℕ) (P : w319061 k ι τ) : Prop :=
  v601406 K n P ∧ P.IsWeightedHomogeneous (fun p => m p.1) e ∧ P.weightedTotalDegree (fun p => m p.1 - 1) ≤ κ

section
variable {m : ι → ℕ} {n n' e e' κ κ' : ℕ} {P P' : w319061 k ι τ}
theorem w207081 {σ : Type} (w : σ → ℕ) (P P' : MvPolynomial σ k) {a b : ℕ}
    (hP : P.weightedTotalDegree w ≤ a) (hP' : P'.weightedTotalDegree w ≤ b) :
    (P * P').weightedTotalDegree w ≤ a + b := by
  classical
  unfold weightedTotalDegree at *
  rw [Finset.sup_le_iff] at *
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul P P' hd)
  rw [map_add]
  exact Nat.add_le_add (hP x hx) (hP' y hy)

theorem w413117 {σ : Type} (w : σ → ℕ) (P P' : MvPolynomial σ k) (c : k) {a : ℕ}
    (hP : P.weightedTotalDegree w ≤ a) (hP' : P'.weightedTotalDegree w ≤ a) :
    (P + c • P').weightedTotalDegree w ≤ a := by
  classical
  unfold weightedTotalDegree at *
  rw [Finset.sup_le_iff] at *
  intro d hd
  rcases Finset.mem_union.mp (support_add hd) with h | h
  · exact hP d h
  · exact hP' d (support_smul h)

theorem w883002 {σ σ' : Type} (f : σ → σ') (w : σ' → ℕ) (u : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain f u) = Finsupp.weight (w ∘ f) u := by
  classical
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem w018098 {σ σ' : Type} (f : σ → σ') (w : σ' → ℕ) (Q : MvPolynomial σ k) {e : ℕ}
    (h : Q.IsWeightedHomogeneous (w ∘ f) e) : (rename f Q).IsWeightedHomogeneous w e := by
  classical
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero f Q d hd
  rw [w883002]
  exact h hu

theorem w391703.mul (h : w391703 K m n e κ P) (h' : w391703 K m n' e' κ' P') : w391703 K m (n + n') (e + e') (κ + κ') (P * P') := by
  refine ⟨fun D D' U hU y => ?_, h.2.1.mul h'.2.1, w207081 _ _ _ h.2.2 h'.2.2⟩
  rw [map_mul, map_mul, h.1 D D' U hU y, h'.1 D D' U hU y, pow_add]
  ring
theorem w391703.add (h : w391703 K m n e κ P) (h' : w391703 K m n e κ P') (c : k) : w391703 K m n e κ (P + c • P') := by
  refine ⟨fun D D' U hU y => ?_, ?_, w413117 _ _ _ c h.2.2 h'.2.2⟩
  · rw [map_add, map_smul, map_add, map_smul, h.1 D D' U hU y, h'.1 D D' U hU y, mul_add, mul_smul_comm]
  · exact (weightedHomogeneousSubmodule k _ e).add_mem h.2.1 ((weightedHomogeneousSubmodule k _ e).smul_mem c h'.2.1)
theorem w391703.v185148 {Q : MvPolynomial ι k} (h : Q.IsWeightedHomogeneous m e) (h' : Q.weightedTotalDegree (fun i => m i - 1) ≤ κ) :
    w391703 K m 0 e κ (rename (fun i => (i, ([] : List (Fin τ)))) Q) := by
  refine ⟨fun D D' U hU y => ?_, w018098 _ _ Q h, ?_⟩
  · simp only [ev, aeval_rename, pow_zero, one_mul]
    rfl
  · rw [weightedTotalDegree_rename_of_injective (fun a b hab => (Prod.mk.inj hab).1)]
    exact h'
theorem w707972 (f g : ι → ℕ) (e₁ e₂ κ₁ κ₂ : ℕ) (A B : w319061 k ι τ)
    (hA : A ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₁ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₁})
    (hB : B ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₂ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₂}) :
    A * B ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₁ + e₂ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₁ + κ₂} := by
  classical
  rw [mem_restrictSupport_iff] at *
  intro d hd
  obtain ⟨d₁, h₁, d₂, h₂, rfl⟩ := Finset.mem_add.1 (support_mul A B hd)
  obtain ⟨a1, a2⟩ := hA h₁
  obtain ⟨w747348, w583709⟩ := hB h₂
  refine ⟨?_, ?_⟩
  · rw [map_add, a1, w747348]
  · rw [map_add]; omega

theorem w237075 (f g : ι → ℕ) (c : k) :
    (C c : w319061 k ι τ) ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = 0 ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ 0} := by
  rw [mem_restrictSupport_iff, ← monomial_zero']
  intro d hd
  have := support_monomial_subset hd
  rw [Finset.mem_singleton] at this
  subst this
  simp

theorem w732527 {α : Type} (f g : ι → ℕ) (s : Finset α) (F : α → w319061 k ι τ) (de w614456 : α → ℕ)
    (h : ∀ i ∈ s, F i ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = de i ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ w614456 i}) :
    (∏ i ∈ s, F i) ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = ∑ i ∈ s, de i ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ ∑ i ∈ s, w614456 i} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := w237075 f g (τ := τ) (1 : k)
    rw [C_1] at h1
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact w707972 f g _ _ _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w597309 (f g : ι → ℕ) (N : Matrix (Fin τ) (Fin τ) (w319061 k ι τ)) (de : Fin τ → ℕ)
    (h : ∀ r c, N r c ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = de r ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ 0}) :
    N.det ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = ∑ r, de r ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ 0} := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  refine Submodule.smul_of_tower_mem _ _ ?_
  have := w732527 f g Finset.univ (fun i => N (σ i) i) (fun i => de (σ i)) (fun _ => 0)
    (fun i _ => h (σ i) i)
  simpa [Equiv.sum_comp σ de] using this

theorem w974523 (f g : ι → ℕ) (e₁ κ₁ : ℕ) (a : Fin τ) (A : w319061 k ι τ)
    (hA : A ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₁ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₁}) :
    mkDerivation k (fun p : ι × List (Fin τ) => (X (p.1, a :: p.2) : w319061 k ι τ)) A ∈
      restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₁ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₁} := by
  classical
  rw [as_sum A, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [mkDerivation_monomial]
  refine Submodule.smul_of_tower_mem _ _ ?_
  rw [Finsupp.sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [smul_eq_mul, X, monomial_mul_monomial, mem_restrictSupport_iff]
  intro d' hd'
  have h' := support_monomial_subset hd'
  rw [Finset.mem_singleton] at h'
  subst h'
  have w317364 := ((mem_restrictSupport_iff k).1 hA) hd
  have hle : Finsupp.single i 1 ≤ d := by
    rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
  have key : ∀ w : ι → ℕ, Finsupp.weight (fun p : ι × List (Fin τ) => w p.1)
      (d - Finsupp.single i 1 + Finsupp.single (i.1, a :: i.2) 1) =
      Finsupp.weight (fun p : ι × List (Fin τ) => w p.1) d := by
    intro w
    conv_rhs => rw [← tsub_add_cancel_of_le hle]
    simp [map_add, Finsupp.weight_single]
  simp only [Set.mem_ofPred_eq, key]
  exact w317364

theorem w301634 (f g : ι → ℕ) (e₁ κ₁ : ℕ) (A : w319061 k ι τ) :
    (A.IsWeightedHomogeneous (fun p : ι × List (Fin τ) => f p.1) e₁ ∧
      A.weightedTotalDegree (fun p : ι × List (Fin τ) => g p.1) ≤ κ₁) ↔
    A ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₁ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₁} := by
  rw [mem_restrictSupport_iff]
  constructor
  · rintro ⟨h1, h2⟩ d hd
    exact ⟨h1 (mem_support_iff.1 hd), (le_weightedTotalDegree _ hd).trans h2⟩
  · intro h
    refine ⟨fun d hd => (h (mem_support_iff.2 hd)).1, ?_⟩
    unfold weightedTotalDegree
    exact Finset.sup_le fun d hd => (h hd).2

theorem w410822 (D : Fin τ → Derivation k K K) (y : ι → K) (a : Fin τ) (A : w319061 k ι τ) :
    ev D y (mkDerivation k (fun p : ι × List (Fin τ) => (X (p.1, a :: p.2) : w319061 k ι τ)) A) = D a (ev D y A) := by
  have hX : ∀ q : ι × List (Fin τ), ev D y (X (q.1, a :: q.2)) = D a (ev D y (X q)) := fun q => by
    simp only [ev, aeval_X]; rfl
  induction A using MvPolynomial.induction_on with
  | C c =>
    have hc : (C c : w319061 k ι τ) = algebraMap k _ c := rfl
    rw [hc, Derivation.map_algebraMap, map_zero, AlgHom.commutes, Derivation.map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p q hp => simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, mkDerivation_X, hp, hX]

theorem w806181 (f g : ι → ℕ) (e₁ e₂ κ₁ κ₂ : ℕ) (A : w319061 k ι τ) (he : e₁ = e₂) (hk : κ₁ ≤ κ₂)
    (hA : A ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₁ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₁}) :
    A ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₂ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₂} := by
  refine restrictSupport_mono k ?_ hA
  rintro d ⟨h1, h2⟩
  exact ⟨he ▸ h1, h2.trans hk⟩

theorem w149359 (e' : ℕ) (a : Fin τ) : (∑ r : Fin τ, if r = a then 0 else e') = (τ - 1) * e' := by
  have h1 : (∑ r : Fin τ, if r = a then 0 else e') + ∑ r : Fin τ, (if r = a then e' else 0) = ∑ _r : Fin τ, e' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at h1
  have hτ := a.pos
  obtain ⟨t, rfl⟩ : ∃ t, τ = t + 1 := ⟨τ - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [add_mul, one_mul] at h1
  omega

theorem w508942 (e' e₁ n₁ : ℕ) (hτ : 1 ≤ τ) :
    τ * e' + ((τ - 1) * e' + (e₁ + (2 * τ - 1) * e' * n₁)) = e₁ + (2 * τ - 1) * e' * (n₁ + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, τ = t + 1 := ⟨τ - 1, by omega⟩
  have h2 : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
  rw [Nat.add_sub_cancel, h2]
  ring

theorem w890098 (D : Fin τ → Derivation k K K) (y : ι → K) (s : Fin τ → w319061 k ι τ) :
    (ev D y).mapMatrix (Matrix.of fun a c =>
      mkDerivation k (fun p : ι × List (Fin τ) => (X (p.1, a :: p.2) : w319061 k ι τ)) (s c)) =
    Matrix.of fun a c => D a (ev D y (s c)) := by
  ext a c
  simp [w410822]

theorem w363038 (D : Fin τ → Derivation k K K) (y : ι → K) (s : Fin τ → w319061 k ι τ) (b a : Fin τ) :
    ev D y ((Matrix.of fun a c =>
      mkDerivation k (fun p : ι × List (Fin τ) => (X (p.1, a :: p.2) : w319061 k ι τ)) (s c)).adjugate b a) =
    (Matrix.of fun a c => D a (ev D y (s c))).adjugate b a := by
  rw [← w890098 D y s, ← AlgHom.map_adjugate]
  rfl

theorem w918609 (D : Fin τ → Derivation k K K) (y : ι → K) (s : Fin τ → w319061 k ι τ) :
    ev D y ((Matrix.of fun a c =>
      mkDerivation k (fun p : ι × List (Fin τ) => (X (p.1, a :: p.2) : w319061 k ι τ)) (s c)).det) =
    (Matrix.of fun a c => D a (ev D y (s c))).det := by
  rw [AlgHom.map_det, w890098 D y s]

theorem w848888 (D D' : Fin τ → Derivation k K K) (M : Matrix (Fin τ) (Fin τ) K)
    (hD : ∀ a x, D a x = ∑ c, M a c * D' c x) (b : Fin τ) (x : K) :
    ∑ a, M.adjugate b a * D a x = M.det * D' b x := by
  simp_rw [hD, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem w896470 (D D' : Fin τ → Derivation k K K) (U M : Matrix (Fin τ) (Fin τ) K)
    (hU : ∀ a x, D' a x = ∑ c, U a c * D c x) (b : Fin τ) (x : K) :
    ∑ a, (U * M).adjugate b a * D' a x = U.det * ∑ a, M.adjugate b a * D a x := by
  rw [Matrix.adjugate_mul_distrib, Finset.mul_sum]
  simp_rw [hU, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Matrix.mul_apply, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]

theorem w579658 (δ : K → K) (hδ : ∀ x z, δ (x * z) = x * δ z + z * δ x) (u : K) (N : ℕ) :
    u * δ (u ^ N) = N * u ^ N * δ u := by
  induction N with
  | zero =>
    have h1 : δ 1 = 0 := by
      have := hδ 1 1
      simp only [one_mul, mul_one] at this
      linear_combination -this
    simp [h1]
  | succ N ih =>
    rw [pow_succ, hδ]
    push_cast
    linear_combination u * ih

theorem w839260 (D : Fin τ → Derivation k K K) (c : Fin τ → K) (x z : K) :
    ∑ a, c a * D a (x * z) = x * ∑ a, c a * D a z + z * ∑ a, c a * D a x := by
  simp only [Derivation.leibniz, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem w599212 (m : ι → ℕ) (e' : ℕ) (s : Fin τ → w319061 k ι τ) (hs : ∀ a, w391703 K m 0 e' 0 (s a)) :
    w391703 K m 1 (τ * e') 0 (Matrix.of fun a c =>
      mkDerivation k (fun p : ι × List (Fin τ) => (X (p.1, a :: p.2) : w319061 k ι τ)) (s c)).det := by
  refine ⟨?_, (w301634 m (fun i => m i - 1) _ _ _).2 ?_⟩
  · intro D D' U hU y
    rw [w918609, w918609, pow_one, ← Matrix.det_mul]
    congr 1
    ext a c
    rw [Matrix.of_apply, Matrix.mul_apply, hU, (hs c).1 D D' U hU y, pow_zero, one_mul]
    rfl
  · have hs' : ∀ c, s c ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => m p.1) d = e' ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => (fun i => m i - 1) p.1) d ≤ 0} := fun c =>
      (w301634 m (fun i => m i - 1) e' 0 (s c)).1 (hs c).2
    have := w597309 m (fun i => m i - 1) _ (fun _ => e')
      (fun r c => w974523 m (fun i => m i - 1) e' 0 r (s c) (hs' c))
    exact w806181 m (fun i => m i - 1) _ (τ * e') _ 0 _ (by simp) le_rfl this

theorem w334587 (m : ι → ℕ) (e e' κ : ℕ) (s : Fin τ → w319061 k ι τ) (hs : ∀ a, w391703 K m 0 e' 0 (s a))
    (P : w319061 k ι τ) (hP : w391703 K m 0 e κ P) (l : List (Fin τ)) :
    ∃ Q : w319061 k ι τ, w391703 K m (2 * l.length) (e + (2 * τ - 1) * e' * l.length) κ Q ∧
      ∀ (D D' : Fin τ → Derivation k K K) (y : ι → K), (∀ a x, D a x = ∑ b, D a (ev D y (s b)) * D' b x) →
        ev D y Q = v511422 D (fun b => ev D y (s b)) ^ (2 * l.length) * w955610.w107538 D' l (ev D y P) := by
  induction l with
  | nil => exact ⟨P, by simpa using hP, fun D D' y _ => by simp [w955610.w107538]⟩
  | cons b l ih =>
    obtain ⟨Q, hQ, w075955⟩ := ih
    have w513829 := w599212 (K := K) m e' s hs
    set Δ : Fin τ → Derivation k (w319061 k ι τ) (w319061 k ι τ) := fun a =>
      mkDerivation k (fun p : ι × List (Fin τ) => (X (p.1, a :: p.2) : w319061 k ι τ)) with hΔ
    set Mf : Matrix (Fin τ) (Fin τ) (w319061 k ι τ) := Matrix.of fun a c => Δ a (s c) with hMf
    set J := Mf.det with w094489
    have w000881 : ∀ (D : Fin τ → Derivation k K K) (y : ι → K) (a : Fin τ) (A : w319061 k ι τ),
        ev D y (Δ a A) = D a (ev D y A) := fun D y a A => w410822 D y a A
    have hadj : ∀ (D : Fin τ → Derivation k K K) (y : ι → K) (b a : Fin τ),
        ev D y (Mf.adjugate b a) = (Matrix.of fun a c => D a (ev D y (s c))).adjugate b a :=
      fun D y b a => w363038 D y s b a
    have w557112 : ∀ (D : Fin τ → Derivation k K K) (y : ι → K),
        ev D y J = (Matrix.of fun a c => D a (ev D y (s c))).det := fun D y => w918609 D y s
    have hτ : 1 ≤ τ := b.pos
    have hs' : ∀ c, s c ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => m p.1) d = e' ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => (fun i => m i - 1) p.1) d ≤ 0} := fun c =>
      (w301634 m (fun i => m i - 1) e' 0 (s c)).1 (hs c).2
    have hQ' : Q ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => m p.1) d = (e + (2 * τ - 1) * e' * l.length) ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => (fun i => m i - 1) p.1) d ≤ κ} :=
      (w301634 m (fun i => m i - 1) _ _ Q).1 hQ.2
    have w812727 : J ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => m p.1) d = (τ * e') ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => (fun i => m i - 1) p.1) d ≤ 0} := (w301634 m (fun i => m i - 1) _ _ _).1 w513829.2
    have w430939 : ∀ a, Mf.adjugate b a ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => m p.1) d = ((τ - 1) * e') ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => (fun i => m i - 1) p.1) d ≤ 0} := by
      intro a
      rw [Matrix.adjugate_apply]
      have := w597309 m (fun i => m i - 1) (Mf.updateRow a (Pi.single b 1))
        (fun r => if r = a then 0 else e') ?_
      · exact w806181 m (fun i => m i - 1) _ ((τ - 1) * e') _ 0 _ (w149359 e' a) le_rfl this
      · intro r c
        rw [Matrix.updateRow_apply]
        split_ifs with hr
        · rw [Pi.single_apply]
          split_ifs
          · have h1 := w237075 m (fun i => m i - 1) (τ := τ) (1 : k)
            rw [C_1] at h1
            exact h1
          · exact Submodule.zero_mem _
        · exact w974523 m (fun i => m i - 1) e' 0 r (s c) (hs' c)
    have hδ : ∀ (A : w319061 k ι τ) (e₁ κ₁ : ℕ), A ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => m p.1) d = e₁ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => (fun i => m i - 1) p.1) d ≤ κ₁} →
        (∑ a, Mf.adjugate b a * Δ a A) ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => m p.1) d = ((τ - 1) * e' + e₁) ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => (fun i => m i - 1) p.1) d ≤ κ₁} := by
      intro A e₁ κ₁ hA
      refine Submodule.sum_mem _ fun a _ => ?_
      exact w806181 m (fun i => m i - 1) _ ((τ - 1) * e' + e₁) _ κ₁ _ rfl (by simp)
        (w707972 m (fun i => m i - 1) _ _ _ _ _ _ (w430939 a)
          (w974523 m (fun i => m i - 1) e₁ κ₁ a A hA))
    refine ⟨J * (∑ a, Mf.adjugate b a * Δ a Q) - (2 * l.length) • (Q * ∑ a, Mf.adjugate b a * Δ a J),
      ⟨?_, (w301634 m (fun i => m i - 1) (e + (2 * τ - 1) * e' * (b :: l).length) κ _).2 ?_⟩, ?_⟩
    · intro D D'' U hU y
      have hM : (Matrix.of fun a c => D'' a (ev D'' y (s c))) = U * Matrix.of fun a c => D a (ev D y (s c)) := by
        ext a c
        rw [Matrix.of_apply, Matrix.mul_apply, hU, (hs c).1 D D'' U hU y, pow_zero, one_mul]
        rfl
      have w073787 : ev D'' y J = U.det * ev D y J := by rw [w557112, w557112, hM, Matrix.det_mul]
      have w127002 := hQ.1 D D'' U hU y
      simp only [map_sub, map_mul, map_nsmul, map_sum, w000881, hadj, hM, w073787, w127002]
      simp only [w896470 D D'' U _ hU, w839260, nsmul_eq_mul, List.length_cons]
      have w462571 := w579658 (fun x => ∑ a, (Matrix.of fun a c => D a (ev D y (s c))).adjugate b a * D a x)
        (fun x z => w839260 D _ x z) U.det (2 * l.length)
      beta_reduce at w462571
      linear_combination (U.det * ev D y J * ev D y Q) * w462571
    · rw [List.length_cons]
      refine Submodule.sub_mem _ ?_ (Submodule.smul_of_tower_mem _ _ ?_)
      · exact w806181 m (fun i => m i - 1) _ (e + (2 * τ - 1) * e' * (l.length + 1)) _ κ _ (w508942 e' e l.length hτ) (by simp)
          (w707972 m (fun i => m i - 1) _ _ _ _ _ _ w812727 (hδ Q _ _ hQ'))
      · exact w806181 m (fun i => m i - 1) _ (e + (2 * τ - 1) * e' * (l.length + 1)) _ κ _ (by rw [← w508942 e' e l.length hτ]; ring) (by simp)
          (w707972 m (fun i => m i - 1) _ _ _ _ _ _ hQ' (hδ J _ _ w812727))
    · intro D D' y hD
      have hfr := fun x => w848888 D D' (Matrix.of fun a c => D a (ev D y (s c))) hD b x
      have w083319 : v511422 D (fun b => ev D y (s b)) = (Matrix.of fun a c => D a (ev D y (s c))).det := rfl
      have w197245 : w955610.w107538 D' (b :: l) (ev D y P) = D' b (w955610.w107538 D' l (ev D y P)) := rfl
      rw [w197245, w083319]
      have w146387 := w075955 D D' y hD
      rw [w083319] at w146387
      simp only [map_sub, map_mul, map_nsmul, map_sum, w000881, hadj, w557112, nsmul_eq_mul, map_natCast, List.length_cons]
      simp only [hfr]
      rw [w146387]
      simp only [Derivation.leibniz, smul_eq_mul]
      have w462571 := w579658 (D' b) (fun x z => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])
        (Matrix.of fun a c => D a (ev D y (s c))).det (2 * l.length)
      linear_combination ((Matrix.of fun a c => D a (ev D y (s c))).det * w955610.w107538 D' l (ev D y P)) * w462571

theorem w391703.w107538 (s : Fin τ → w319061 k ι τ) (hs : ∀ a, w391703 K m 0 e' 0 (s a)) (h : w391703 K m 0 e κ P) (l : List (Fin τ)) :
    ∃ J Q : w319061 k ι τ, w391703 K m 1 (τ * e') 0 J ∧ w391703 K m (2 * l.length) (e + (2 * τ - 1) * e' * l.length) κ Q ∧
      ∀ (D D' : Fin τ → Derivation k K K) (y : ι → K), (∀ a x, D a x = ∑ b, D a (ev D y (s b)) * D' b x) →
        ev D y J = v511422 D (fun b => ev D y (s b)) ∧ ev D y Q = ev D y J ^ (2 * l.length) * w955610.w107538 D' l (ev D y P) := by
  obtain ⟨Q, hQ, w075955⟩ := w334587 (K := K) m e e' κ s hs P h l
  exact ⟨_, Q, w599212 m e' s hs, hQ, fun D D' y hD =>
    ⟨w918609 D y s, by rw [w918609 D y s]; exact w075955 D D' y hD⟩⟩
def w087945 {σ : Type} (w w' : σ → ℕ) (e κ : ℕ) (Q : MvPolynomial σ k) : Prop :=
  ∀ s ∈ Q.support, Finsupp.weight w s = e ∧ Finsupp.weight w' s ≤ κ

theorem w591830 {σ : Type} (w w' : σ → ℕ) (e κ : ℕ) : w087945 (k := k) w w' e κ 0 := by
  intro s hs; simp at hs

theorem w154888 {σ : Type} (w w' : σ → ℕ) (e κ : ℕ) (Q R : MvPolynomial σ k)
    (hQ : w087945 w w' e κ Q) (hR : w087945 w w' e κ R) : w087945 w w' e κ (Q + R) := by
  classical
  intro s hs
  rcases Finset.mem_union.1 (MvPolynomial.support_add hs) with h | h
  exacts [hQ s h, hR s h]

theorem w652824 {σ : Type} (w w' : σ → ℕ) (e κ : ℕ) (Q : MvPolynomial σ k)
    (hQ : w087945 w w' e κ Q) : w087945 w w' e κ (-Q) := by
  intro s hs; rw [MvPolynomial.support_neg] at hs; exact hQ s hs

theorem w467102 {σ : Type} (w w' : σ → ℕ) (e κ : ℕ) (c : k) (Q : MvPolynomial σ k)
    (hQ : w087945 w w' e κ Q) : w087945 w w' e κ (c • Q) := by
  intro s hs; exact hQ s (MvPolynomial.support_smul hs)

theorem w266661 {σ α : Type} (w w' : σ → ℕ) (e κ : ℕ) (S : Finset α) (Q : α → MvPolynomial σ k)
    (hQ : ∀ a ∈ S, w087945 w w' e κ (Q a)) : w087945 w w' e κ (∑ a ∈ S, Q a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using w591830 (k := k) w w' e κ
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact w154888 w w' e κ _ _ (hQ a (Finset.mem_insert_self a S))
      (ih fun b hb => hQ b (Finset.mem_insert_of_mem hb))

theorem w136652 {σ : Type} (w w' : σ → ℕ) (e κ e' κ' : ℕ) (Q R : MvPolynomial σ k)
    (hQ : w087945 w w' e κ Q) (hR : w087945 w w' e' κ' R) :
    w087945 w w' (e + e') (κ + κ') (Q * R) := by
  classical
  intro s hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul Q R hs)
  obtain ⟨h1, h2⟩ := hQ a ha
  obtain ⟨h3, h4⟩ := hR b hb
  simp only [map_add]
  exact ⟨by omega, by omega⟩

theorem w863611 {σ : Type} (w w' : σ → ℕ) (κ : ℕ) : w087945 (k := k) w w' 0 κ 1 := by
  intro s hs
  rw [show (1 : MvPolynomial σ k) = monomial 0 1 from rfl] at hs
  rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hs)]; simp

theorem w791804 {σ α : Type} (w w' : σ → ℕ) (d c : α → ℕ) (S : Finset α) (Q : α → MvPolynomial σ k)
    (hQ : ∀ a ∈ S, w087945 w w' (d a) (c a) (Q a)) :
    w087945 w w' (∑ a ∈ S, d a) (∑ a ∈ S, c a) (∏ a ∈ S, Q a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using w863611 (k := k) w w' 0
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact w136652 w w' _ _ _ _ _ _ (hQ a (Finset.mem_insert_self a S))
      (ih fun b hb => hQ b (Finset.mem_insert_of_mem hb))

theorem w694602 {σ : Type} (w : σ → ℕ) (x : σ) : Finsupp.weight w (Finsupp.single x 1) = w x := by
  simp [Finsupp.weight_apply]

theorem w750008 {σ : Type} (w w' : σ → ℕ) {r : ℕ} (d d' : Fin r → ℕ) (κ : ℕ)
    (M : Matrix (Fin r) (Fin r) (MvPolynomial σ k)) (hM : ∀ a b, w087945 w w' (d a + d' b) κ (M a b)) :
    w087945 w w' (∑ a, d a + ∑ b, d' b) (r * κ) M.det := by
  rw [Matrix.det_apply]
  apply w266661
  intro π _
  have hp := w791804 w w' (fun i => d (π i) + d' i) (fun _ => κ) Finset.univ (fun i => M (π i) i)
    (fun i _ => hM _ _)
  have e1 : ∑ i, (d (π i) + d' i) = ∑ a, d a + ∑ b, d' b := by rw [Finset.sum_add_distrib, Equiv.sum_comp]
  have e2 : ∑ _i : Fin r, κ = r * κ := by simp
  rw [e1, e2] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · rw [h, one_smul]; exact hp
  · rw [h, Units.neg_smul, one_smul]; exact w652824 _ _ _ _ _ hp

theorem w058960 {σ : Type} (w w' : σ → ℕ) (f : σ → σ) (hf : ∀ v, w (f v) = w v)
    (hf' : ∀ v, w' (f v) = w' v) (e κ : ℕ) (Q : MvPolynomial σ k) (hQ : w087945 w w' e κ Q) :
    w087945 w w' e κ (MvPolynomial.mkDerivation k (fun v => (X (f v) : MvPolynomial σ k)) Q) := by
  classical
  rw [Q.as_sum, map_sum]
  apply w266661
  intro s hs
  obtain ⟨h1, h2⟩ := hQ s hs
  rw [MvPolynomial.mkDerivation_monomial]
  apply w467102
  unfold Finsupp.sum
  apply w266661
  intro v w573381
  simp only []
  rw [smul_eq_mul, X, monomial_mul_monomial]
  have hle : Finsupp.single v 1 ≤ s := by
    rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 w573381)
  have hs' : s = (s - Finsupp.single v 1) + Finsupp.single v 1 := (tsub_add_cancel_of_le hle).symm
  intro u hu
  rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hu)]
  have a1 := congrArg (Finsupp.weight w) hs'
  have a2 := congrArg (Finsupp.weight w') hs'
  simp only [map_add, w694602] at a1 a2 ⊢
  rw [hf, hf']
  exact ⟨by omega, by omega⟩

theorem w493320 {σ : Type} (w w' : σ → ℕ) (e κ : ℕ) (Q : MvPolynomial σ k)
    (h1 : Q.IsWeightedHomogeneous w e) (h2 : Q.weightedTotalDegree w' ≤ κ) : w087945 w w' e κ Q :=
  fun _ hs => ⟨h1 (MvPolynomial.mem_support_iff.1 hs), (le_weightedTotalDegree w' hs).trans h2⟩

theorem w308384 {σ : Type} (w w' : σ → ℕ) (e κ : ℕ) (Q : MvPolynomial σ k)
    (h : w087945 w w' e κ Q) : Q.IsWeightedHomogeneous w e ∧ Q.weightedTotalDegree w' ≤ κ := by
  refine ⟨fun s hs => (h s (MvPolynomial.mem_support_iff.2 hs)).1, ?_⟩
  unfold weightedTotalDegree
  exact Finset.sup_le fun s hs => (h s hs).2

def w633020 (j : Fin τ) : Derivation k (w319061 k ι τ) (w319061 k ι τ) :=
  MvPolynomial.mkDerivation k fun v => (X (v.1, j :: v.2) : w319061 k ι τ)

theorem w235743 (D : Fin τ → Derivation k K K) (y : ι → K) (j : Fin τ) (Q : w319061 k ι τ) :
    ev D y (w633020 j Q) = D j (ev D y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, AlgHom.commutes, Derivation.map_algebraMap,
      map_zero]
  | add Q R hQ hR => rw [map_add, map_add, hQ, hR, map_add, map_add]
  | mul_X Q v hQ =>
    rw [Derivation.leibniz, map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hQ]
    simp [w633020, ev, w107538, smul_eq_mul]

theorem w473473 {t : ℕ} (D : Fin (t + 1) → Derivation k K K) (x : K) (s : Fin t → K) :
    v511422 D (Fin.cons x s) = ∑ i : Fin (t + 1),
      ((-1) ^ (i : ℕ) * (Matrix.of fun a b : Fin t => D (i.succAbove a) (s b)).det) * D i x := by
  unfold v511422
  rw [Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (Matrix.of fun a b => D a ((Fin.cons x s : Fin (t + 1) → K) b)).submatrix i.succAbove Fin.succ =
      Matrix.of fun a b : Fin t => D (i.succAbove a) (s b) := by
    ext a b; simp
  rw [h]; simp only [Matrix.of_apply, Fin.cons_zero]; ring

theorem w653732 {α : Type} (S : Finset α) (E : α → Derivation k K K) (x : K) :
    (∑ i ∈ S, E i) x = ∑ i ∈ S, E i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

def w860263 {t : ℕ} (p : Fin t → w319061 k ι (t + 1)) (Q : w319061 k ι (t + 1)) : w319061 k ι (t + 1) :=
  ∑ i : Fin (t + 1), ((-1 : k) ^ (i : ℕ)) •
    ((Matrix.of fun a b : Fin t => w633020 (i.succAbove a) (p b)).det * w633020 i Q)

theorem w008800 {t : ℕ} (p : Fin t → w319061 k ι (t + 1)) (D : Fin (t + 1) → Derivation k K K) (y : ι → K)
    (Q : w319061 k ι (t + 1)) : ev D y (w860263 p Q) = v511422 D (Fin.cons (ev D y Q) fun a => ev D y (p a)) := by
  rw [w473473, w860263, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_mul, AlgHom.map_det, w235743, Algebra.smul_def, map_pow, map_neg, map_one, mul_assoc]
  congr 3
  ext a b; simp [w235743]

theorem w320976 {t : ℕ} (p : Fin t → w319061 k ι (t + 1)) (D : Fin (t + 1) → Derivation k K K) (y : ι → K)
    (a : ℕ) (Q : w319061 k ι (t + 1)) : ev D y ((w860263 p)^[a] Q) =
      (fun x => v511422 D (Fin.cons x fun b => ev D y (p b)))^[a] (ev D y Q) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', w008800, ih]

theorem w673723 (m : ι → ℕ) (j : Fin τ) (e κ : ℕ) (Q : w319061 k ι τ)
    (hQ : w087945 (fun v => m v.1) (fun v => m v.1 - 1) e κ Q) :
    w087945 (fun v => m v.1) (fun v => m v.1 - 1) e κ (w633020 j Q) :=
  w058960 _ _ (fun v : ι × List (Fin τ) => (v.1, j :: v.2)) (fun _ => rfl) (fun _ => rfl) e κ Q hQ

theorem w796901 (m : ι → ℕ) {t : ℕ} (p : Fin t → w319061 k ι (t + 1))
    (hp : ∀ b, w087945 (fun v => m v.1) (fun v => m v.1 - 1) 1 0 (p b)) (e κ : ℕ) (Q : w319061 k ι (t + 1))
    (hQ : w087945 (fun v => m v.1) (fun v => m v.1 - 1) e κ Q) :
    w087945 (fun v => m v.1) (fun v => m v.1 - 1) (e + t) κ (w860263 p Q) := by
  unfold w860263
  apply w266661
  intro i _
  apply w467102
  have w557112 := w750008 (fun v : ι × List (Fin (t + 1)) => m v.1) (fun v => m v.1 - 1) (fun _ => 0)
    (fun _ => 1) 0 (Matrix.of fun a b : Fin t => w633020 (i.succAbove a) (p b))
    (fun a b => by simpa using w673723 m (i.succAbove a) 1 0 (p b) (hp b))
  simp only [Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    zero_add, mul_zero] at w557112
  have := w136652 _ _ _ _ _ _ _ _ w557112 (w673723 m i e κ Q hQ)
  rwa [add_comm t e, zero_add] at this

theorem w207583 (m : ι → ℕ) {t : ℕ} (p : Fin t → w319061 k ι (t + 1))
    (hp : ∀ b, w087945 (fun v => m v.1) (fun v => m v.1 - 1) 1 0 (p b)) (e κ : ℕ) (Q : w319061 k ι (t + 1))
    (hQ : w087945 (fun v => m v.1) (fun v => m v.1 - 1) e κ Q) (a : ℕ) :
    w087945 (fun v => m v.1) (fun v => m v.1 - 1) (e + a * t) κ ((w860263 p)^[a] Q) := by
  induction a with
  | zero => simpa using hQ
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    have := w796901 m p hp _ κ _ ih
    rwa [show e + a * t + t = e + (a + 1) * t by ring] at this

theorem w391703.v778588 {t r : ℕ} (p : Fin t → w319061 k ι (t + 1)) (hp : ∀ a, w391703 K m 0 1 0 (p a)) (g : Fin r → w319061 k ι (t + 1))
    (e : Fin r → ℕ) (hg : ∀ a, w391703 K m n (e a) κ (g a)) : ∃ W : w319061 k ι (t + 1),
    w391703 K m (n * r + r.choose 2) (∑ a, e a + t * r.choose 2) (r * κ) W ∧ ∀ (D : Fin (t + 1) → Derivation k K K) (y : ι → K),
      ev D y W = w955610.v778588 (fun x => v511422 D (Fin.cons x fun a => ev D y (p a))) fun a => ev D y (g a) := by
  classical
  have w000881 : ∀ (D : Fin (t + 1) → Derivation k K K) (y : ι → K),
      ev D y (Matrix.of fun a b : Fin r => (w860263 p)^[a] (g b)).det =
        w955610.v778588 (fun x => v511422 D (Fin.cons x fun a => ev D y (p a))) fun a => ev D y (g a) := by
    intro D y
    rw [AlgHom.map_det]; unfold w955610.v778588; congr 1; ext a b; simp [w320976]
  have hp' : ∀ b, w087945 (fun v => m v.1) (fun v => m v.1 - 1) 1 0 (p b) :=
    fun b => w493320 _ _ _ _ _ (hp b).2.1 (hp b).2.2
  have hg' : ∀ b, w087945 (fun v => m v.1) (fun v => m v.1 - 1) (e b) κ (g b) :=
    fun b => w493320 _ _ _ _ _ (hg b).2.1 (hg b).2.2
  refine ⟨_, ⟨?_, ?_⟩, w000881⟩
  · intro D D' U hU y
    rw [w000881 D', w000881 D]
    have hp0 : ∀ b, ev D' y (p b) = ev D y (p b) := fun b => by simpa using (hp b).1 D D' U hU y
    have hg0 : ∀ b, ev D' y (g b) = U.det ^ n * ev D y (g b) := fun b => (hg b).1 D D' U hU y
    have w083319 : ∀ s : Fin (t + 1) → K, v511422 D' s = U.det * v511422 D s := by
      intro s; unfold v511422; rw [← Matrix.det_mul]; congr 1; ext a b; simp [Matrix.mul_apply, hU]
    obtain ⟨w071100, w165578⟩ : ∃ w071100 : Derivation k K K, ∀ x, w071100 x = v511422 D (Fin.cons x fun b => ev D y (p b)) :=
      ⟨∑ i : Fin (t + 1),
        ((-1) ^ (i : ℕ) * (Matrix.of fun a b : Fin t => D (i.succAbove a) (ev D y (p b))).det) • D i,
        fun x => by rw [w473473, w653732]; simp only [Derivation.smul_apply, smul_eq_mul]⟩
    have e1 : (fun x => v511422 D' (Fin.cons x fun b => ev D' y (p b))) = ⇑(U.det • w071100) := by
      funext x; rw [Derivation.smul_apply, smul_eq_mul, w165578, ← w083319]; simp only [hp0]
    have e2 : (fun x => v511422 D (Fin.cons x fun b => ev D y (p b))) = ⇑w071100 := by funext x; rw [w165578]
    have w694113 : (fun b => ev D' y (g b)) = fun b => U.det ^ n * ev D y (g b) := funext hg0
    rw [e1, e2, w694113, w570899, ← pow_mul, pow_add]
  · have hW := w750008 (fun v : ι × List (Fin (t + 1)) => m v.1) (fun v => m v.1 - 1)
      (fun a : Fin r => (a : ℕ) * t) e κ (Matrix.of fun a b : Fin r => (w860263 p)^[a] (g b))
      (fun a b => by
        have h := w207583 m p hp' (e b) κ (g b) (hg' b) a
        rw [Nat.add_comm (e b)] at h; exact h)
    have hs : ∑ a : Fin r, (a : ℕ) * t = t * r.choose 2 := by
      rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => i) r, Finset.sum_range_id, Nat.choose_two_right,
        mul_comm]
    rw [hs, Nat.add_comm (t * r.choose 2)] at hW
    exact w308384 _ _ _ _ _ hW
theorem w707493 (D : Fin τ → Derivation k K K) (c : k) (l : List (Fin τ)) (g : K) :
    w107538 (fun a => algebraMap k K c • D a) l g = algebraMap k K c ^ l.length * w107538 D l g := by
  induction l with
  | nil => simp [w107538]
  | cons a l ih =>
    show (algebraMap k K c • D a) (w107538 _ l g) = _ * D a (w107538 D l g)
    rw [ih, Derivation.smul_apply, ← map_pow, ← Algebra.smul_def, (D a).map_smul, smul_eq_mul, Algebra.smul_def,
      map_pow, List.length_cons, pow_succ]
    ring

theorem w611207 (D : Fin τ → Derivation k K K) (l : List (Fin τ)) (hl : l ≠ []) (g : K) (c : k) :
    w107538 D l (g + algebraMap k K c) = w107538 D l g := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    show D a (w107538 D l _) = D a (w107538 D l g)
    rcases eq_or_ne l [] with rfl | h
    · show D a (g + algebraMap k K c) = D a g
      rw [map_add, Derivation.map_algebraMap, add_zero]
    · rw [ih h]

theorem w393338 {σ : Type} (w w247127 w187560 : σ → ℕ) (h : ∀ p, w p ≤ w247127 p + w187560 p) (μ : σ →₀ ℕ) :
    Finsupp.weight w μ ≤ Finsupp.weight w247127 μ + Finsupp.weight w187560 μ := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => by rw [← mul_add]; exact Nat.mul_le_mul_left _ (h p)

theorem w824872 {σ : Type} (w w247127 w187560 : σ → ℕ) (h : ∀ p, w p = w247127 p + w187560 p) (μ : σ →₀ ℕ) :
    Finsupp.weight w μ = Finsupp.weight w247127 μ + Finsupp.weight w187560 μ := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by rw [← mul_add, h p]

theorem w818242 (w : Option ι → ℕ) (μ : (ι × List (Fin τ)) →₀ ℕ) :
    Finsupp.weight w (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e
      else Finsupp.single none (e * p.2.length)) =
    Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 = [] then w (some p.1) else w none * p.2.length) μ := by
  rw [map_finsuppSum, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)] <;> simp only [smul_eq_mul] <;> ring

theorem w131653 (w : Option ι → ℕ) (ν : Option ι →₀ ℕ) :
    Finsupp.weight w ν = ν none * w none + Finsupp.weight (fun i => w (some i)) ν.some := by
  rw [Finsupp.weight_apply, Finsupp.sum_option_index_smul, Finsupp.weight_apply, smul_eq_mul]

theorem w300560 {σ : Type} (w : σ → ℕ) (q : σ → Prop) [DecidablePred q] (μ : σ →₀ ℕ) :
    Finsupp.weight w (μ.filter q) = Finsupp.weight (fun p => if q p then w p else 0) μ := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.support_filter, Finset.sum_filter, Finsupp.filter_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

theorem w606235 (μ : (ι × List (Fin τ)) →₀ ℕ) (a : k) :
    aeval (fun p : ι × List (Fin τ) => if p.2 = [] then (X (some p.1) : MvPolynomial (Option ι) (w319061 k ι τ))
      else X none ^ p.2.length * C (X p)) (monomial μ a) =
    monomial (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length))
      (monomial (μ.filter fun p => p.2 ≠ []) a) := by
  induction μ using Finsupp.induction with
  | zero => simp only [Finsupp.sum_zero_index, Finsupp.filter_zero, monomial_zero', aeval_C,
      MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  | single_add p e μ hp he ih =>
    rw [show monomial (Finsupp.single p e + μ) a = X p ^ e * monomial μ a by
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]]
    rw [map_mul, map_pow, aeval_X, ih, Finsupp.sum_add_index' (by intro p; split_ifs <;> simp)
      (by intro p e1 e2; split_ifs <;> simp [add_mul]), Finsupp.sum_single_index (by split_ifs <;> simp),
      Finsupp.filter_add]
    by_cases h : p.2 = []
    · simp only [h, ite_true, X_pow_eq_monomial, monomial_mul_monomial, one_mul, ne_eq, not_true_eq_false,
        not_false_eq_true, Finsupp.filter_single_of_neg, zero_add]
    · simp only [h, ite_false]
      rw [mul_pow, ← pow_mul, ← map_pow, X_pow_eq_monomial, X_pow_eq_monomial, mul_assoc, C_mul_monomial,
        monomial_mul_monomial, monomial_mul_monomial, one_mul, Finsupp.filter_single_of_pos (fun q : ι × List (Fin τ) => q.2 ≠ []) h, mul_comm p.2.length e, one_mul]

open Classical in
theorem w870461 (P : w319061 k ι τ) (ν : Option ι →₀ ℕ) :
    (aeval (fun p : ι × List (Fin τ) => if p.2 = [] then (X (some p.1) : MvPolynomial (Option ι) (w319061 k ι τ))
      else X none ^ p.2.length * C (X p)) P).coeff ν = ∑ μ ∈ P.support, if (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length)) = ν then
      monomial (μ.filter fun p => p.2 ≠ []) (P.coeff μ) else 0 := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [w606235, coeff_monomial]

theorem w872200 (P : w319061 k ι τ) (ν : Option ι →₀ ℕ) (d : (ι × List (Fin τ)) →₀ ℕ)
    (hd : d ∈ ((aeval (fun p : ι × List (Fin τ) => if p.2 = [] then (X (some p.1) : MvPolynomial (Option ι) (w319061 k ι τ))
      else X none ^ p.2.length * C (X p)) P).coeff ν).support) :
    ∃ μ ∈ P.support, (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length)) = ν ∧ μ.filter (fun p => p.2 ≠ []) = d := by
  classical
  rw [mem_support_iff, w870461, coeff_sum] at hd
  obtain ⟨μ, hμ, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  split_ifs at h with h1
  · rw [coeff_monomial] at h
    split_ifs at h with h2
    · exact ⟨μ, hμ, h1, h2⟩
    · exact absurd rfl h
  · simp at h

theorem w072855 (D : Fin τ → Derivation k K K) (y : ι → K) (c : k) (c' : ι → k) (P : w319061 k ι τ) :
    eval (fun z : Option ι => Option.elim z (algebraMap k K c) fun i => y i + algebraMap k K (c' i))
      (map (ev D y).toRingHom (aeval (fun p : ι × List (Fin τ) => if p.2 = [] then (X (some p.1) : MvPolynomial (Option ι) (w319061 k ι τ))
      else X none ^ p.2.length * C (X p)) P)) =
    ev (fun a => algebraMap k K c • D a) (fun i => y i + algebraMap k K (c' i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ev, MvPolynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p q hp =>
    simp only [map_mul, hp, aeval_X]
    congr 1
    obtain ⟨i, l⟩ := q
    simp only [ev, aeval_X]
    split_ifs with h
    · subst h
      simp [w107538]
    · rw [w707493, w611207 _ _ h]
      simp [ev, aeval_X]

theorem w626864 (D : Fin τ → Derivation k K K) (y : ι → K) (c : k) (R : w319061 k ι τ) (j : ℕ)
    (hR : R.IsWeightedHomogeneous (fun p => p.2.length) j) :
    ev (fun a => algebraMap k K c • D a) y R = algebraMap k K c ^ j * ev D y R := by
  conv_lhs => rw [R.as_sum]
  conv_rhs => rw [R.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hw := hR (mem_support_iff.1 hμ)
  simp only [ev, aeval_monomial, w707493]
  rw [← hw, Finsupp.weight_apply]
  simp only [mul_pow, Finsupp.prod_mul, ← pow_mul]
  rw [Finsupp.prod, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  simp only [smul_eq_mul, mul_comm (List.length _)]
  ring

theorem w832391 (n : ℕ) (P : w319061 k ι τ) (hP : v601406 K n P) (D D' : Fin τ → Derivation k K K)
    (U : Matrix (Fin τ) (Fin τ) K) (hU : ∀ a x, D' a x = ∑ b, U a b * D b x) (y : ι → K) :
    map (ev D' y).toRingHom (aeval (fun p : ι × List (Fin τ) => if p.2 = [] then (X (some p.1) : MvPolynomial (Option ι) (w319061 k ι τ))
      else X none ^ p.2.length * C (X p)) P) = C (U.det ^ n) * map (ev D y).toRingHom (aeval (fun p : ι × List (Fin τ) => if p.2 = [] then (X (some p.1) : MvPolynomial (Option ι) (w319061 k ι τ))
      else X none ^ p.2.length * C (X p)) P) := by
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  refine MvPolynomial.funext_set (fun z => Option.elim z (Set.range (algebraMap k K))
    fun i => Set.range fun c => y i + algebraMap k K c) ?_ ?_
  · intro z
    cases z with
    | none => exact Set.infinite_range_of_injective (algebraMap k K).injective
    | some i => exact Set.infinite_range_of_injective ((add_right_injective (y i)).comp (algebraMap k K).injective)
  · intro x hx
    obtain ⟨c, hc⟩ := hx none (Set.mem_univ _)
    have h1 : ∀ i, ∃ c : k, y i + algebraMap k K c = x (some i) := fun i => hx (some i) (Set.mem_univ _)
    choose c' hc' using h1
    have hx' : x = fun z => Option.elim z (algebraMap k K c) fun i => y i + algebraMap k K (c' i) := by
      funext z
      cases z with
      | none => exact hc.symm
      | some i => exact (hc' i).symm
    subst hx'
    rw [eval_mul, eval_C, w072855, w072855]
    refine hP _ _ U (fun a x => ?_) _
    rw [Derivation.smul_apply, hU, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul]
    ring

theorem w391703.split (h : w391703 K m n e κ P) : ∃ (s : Finset (MvPolynomial ι k × w319061 k ι τ × ℕ)),
    (∀ q ∈ s, q.2.2 ≤ e ∧ q.2.2 ≤ τ * n + κ ∧ q.1.IsWeightedHomogeneous m (e - q.2.2) ∧ w391703 K m n q.2.2 κ q.2.1 ∧
      q.2.1.IsWeightedHomogeneous (fun p => p.2.length) (τ * n)) ∧
    ∀ (D : Fin τ → Derivation k K K) (y : ι → K), ev D y P = ∑ q ∈ s, aeval y q.1 * ev D y q.2.1 := by
  classical
  obtain ⟨hI, hH, hK⟩ := h
  have hR := w872200 P
  set w390301 := aeval (fun p : ι × List (Fin τ) => if p.2 = [] then (X (some p.1) : MvPolynomial (Option ι) (w319061 k ι τ))
      else X none ^ p.2.length * C (X p)) P with w653643
  have hnone : ∀ μ : (ι × List (Fin τ)) →₀ ℕ, (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length)) none =
      Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 ≠ [] then p.2.length else 0) μ := by
    intro μ
    have h1 := w131653 (fun z : Option ι => Option.elim z 1 fun _ => 0) (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length))
    have h0 : Finsupp.weight (fun _ : ι => (0 : ℕ)) ((μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length))).some = 0 := by simp [Finsupp.weight_apply]
    simp only [Option.elim] at h1
    rw [h0, add_zero, w818242] at h1
    simp only [Option.elim, mul_one, add_zero, one_mul] at h1
    rw [← h1]
    exact congrArg (fun w => Finsupp.weight w μ) (funext fun p => by split_ifs <;> simp_all)
  have hsome : ∀ μ : (ι × List (Fin τ)) →₀ ℕ, Finsupp.weight m ((μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length))).some =
      Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 = [] then m p.1 else 0) μ := by
    intro μ
    have h1 := w131653 (fun z : Option ι => Option.elim z 0 m) (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length))
    rw [w818242] at h1
    simp only [Option.elim, mul_zero, zero_add, zero_mul] at h1
    exact h1.symm
  have hsplit : ∀ (w : ι × List (Fin τ) → ℕ) (μ : (ι × List (Fin τ)) →₀ ℕ), Finsupp.weight w μ =
      Finsupp.weight (fun p => if p.2 = [] then w p else 0) μ +
      Finsupp.weight (fun p => if p.2 ≠ [] then w p else 0) μ := by
    intro w μ
    exact w824872 _ _ _ (fun p => by split_ifs <;> simp_all) μ
  have hlen : ∀ ν, (w390301.coeff ν).IsWeightedHomogeneous (fun p => p.2.length) (ν none) := by
    intro ν d hd
    obtain ⟨μ, -, rfl, rfl⟩ := hR ν d (mem_support_iff.2 hd)
    rw [w300560, hnone]
  have hInv : ∀ ν, v601406 K n (w390301.coeff ν) := by
    intro ν D D' U hU y
    have := congrArg (fun G : MvPolynomial (Option ι) K => G.coeff ν) (w832391 n P hI D D' U hU y)
    simpa only [coeff_map, coeff_C_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using this
  have w579418 : ∀ ν, ν none ≠ τ * n → ∀ (D : Fin τ → Derivation k K K) (y : ι → K), ev D y (w390301.coeff ν) = 0 := by
    intro ν hν D y
    have h1 := hInv ν D (fun a => algebraMap k K 2 • D a) (Matrix.diagonal fun _ => algebraMap k K 2)
      (fun a x => by
        rw [Derivation.smul_apply, smul_eq_mul, Finset.sum_eq_single a
          (fun b _ hb => by rw [Matrix.diagonal_apply_ne _ (Ne.symm hb), zero_mul])
          (fun h => absurd (Finset.mem_univ a) h), Matrix.diagonal_apply_eq]) y
    rw [w626864 _ _ _ _ _ (hlen ν), Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul, ← map_pow, ← map_pow] at h1
    by_contra w713276
    have h2 := (algebraMap k K).injective (mul_right_cancel₀ w713276 h1)
    have h3 : ((2 ^ ν none : ℕ) : k) = ((2 ^ (τ * n) : ℕ) : k) := by push_cast; exact h2
    exact hν (Nat.pow_right_injective le_rfl (Nat.cast_injective h3))
  have hμ : ∀ ν, ∀ μ ∈ P.support, (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length)) = ν →
      Finsupp.weight m ν.some + Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 ≠ [] then m p.1 else 0) μ = e ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 ≠ [] then m p.1 - 1 else 0) μ ≤ κ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 ≠ [] then p.2.length else 0) μ = ν none := by
    intro ν μ w025119 hk
    subst hk
    refine ⟨?_, ?_, (hnone μ).symm⟩
    · have e1 := hsplit (fun p => m p.1) μ
      beta_reduce at e1
      rw [hsome, ← e1]
      exact hH (mem_support_iff.1 w025119)
    · have e1 := hsplit (fun p => m p.1 - 1) μ
      beta_reduce at e1
      calc _ ≤ Finsupp.weight (fun p : ι × List (Fin τ) => m p.1 - 1) μ := by rw [e1]; exact Nat.le_add_left _ _
        _ ≤ κ := (le_weightedTotalDegree _ w025119).trans hK
  refine ⟨(w390301.support.filter fun ν => ν none = τ * n).image
    (fun ν => (monomial ν.some (1 : k), w390301.coeff ν, e - Finsupp.weight m ν.some)), ?_, ?_⟩
  · intro q hq
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨hνs, w011330⟩ := Finset.mem_filter.1 hν
    have w713276 : w390301.coeff ν ≠ 0 := mem_support_iff.1 hνs
    obtain ⟨d, hd⟩ : (w390301.coeff ν).support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
      exact w713276
    obtain ⟨μ, w025119, hk, -⟩ := hR ν d hd
    obtain ⟨he, hκ, hl⟩ := hμ ν μ w025119 hk
    have hle : Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 ≠ [] then m p.1 else 0) μ ≤
        Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 ≠ [] then m p.1 - 1 else 0) μ +
        Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 ≠ [] then p.2.length else 0) μ := by
      refine w393338 _ _ _ (fun p => ?_) μ
      split_ifs with hp
      · have := List.length_pos_of_ne_nil hp
        omega
      · simp
    dsimp only
    refine ⟨Nat.sub_le _ _, by omega, ?_, ⟨hInv ν, ?_, ?_⟩, w011330 ▸ hlen ν⟩
    · exact isWeightedHomogeneous_monomial _ _ _ (by omega)
    · intro d' hd'
      obtain ⟨μ', w299869, hk', rfl⟩ := hR ν d' (mem_support_iff.2 hd')
      obtain ⟨w681963, -, -⟩ := hμ ν μ' w299869 hk'
      simp only [w300560]
      omega
    · rw [weightedTotalDegree]
      refine Finset.sup_le fun d' hd' => ?_
      obtain ⟨μ', w299869, hk', rfl⟩ := hR ν d' hd'
      obtain ⟨-, hκ', -⟩ := hμ ν μ' w299869 hk'
      simp only [w300560]
      exact hκ'
  · intro D y
    have h0 := w072855 D y 1 0 P
    simp only [map_one, one_smul, Pi.zero_apply, map_zero, add_zero] at h0
    have hinj : Set.InjOn (fun ν : Option ι →₀ ℕ => (monomial ν.some (1 : k), w390301.coeff ν, e - Finsupp.weight m ν.some))
        ↑(w390301.support.filter fun ν => ν none = τ * n) := by
      intro w450665 h1 w948310 h2 heq
      have hs : w450665.some = w948310.some := monomial_left_injective one_ne_zero (congrArg Prod.fst heq)
      have hn : w450665 none = w948310 none :=
        (Finset.mem_filter.1 (Finset.mem_coe.1 h1)).2.trans (Finset.mem_filter.1 (Finset.mem_coe.1 h2)).2.symm
      rw [← Finsupp.optionElim_some w450665, ← Finsupp.optionElim_some w948310, hs, hn]
    have hp : ∀ ν ∈ w390301.support, eval (fun z : Option ι => Option.elim z 1 fun i => y i)
        (map (ev D y).toRingHom (monomial ν (w390301.coeff ν))) ≠ 0 → ν none = τ * n := by
      intro ν _ w713276
      by_contra hc
      apply w713276
      rw [map_monomial, eval_monomial]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w579418 ν hc D y, zero_mul]
    rw [Finset.sum_image hinj, ← h0, ← w653643]
    conv_lhs => rw [w390301.as_sum, map_sum, map_sum]
    rw [← Finset.sum_filter_of_ne hp]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_monomial, eval_monomial, aeval_monomial,
      Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Option.elim, one_pow, one_mul, map_one]
    ring
theorem w265810 (v : w877358 k K) (g : K) (x : ℝ) : w553789 v g x ↔ v.w961495 g ⌈x⌉ := by
  rw [w553789, v.w520643, Int.ceil_le]
theorem w619787 {v : w877358 k K} {D : Fin τ → Derivation k K K} {r : ℝ} {y : ι → K} (hy : ∀ i, w022940 v D r 0 (y i))
    (h : P.IsWeightedHomogeneous (fun p => p.2.length) n) : w553789 v (ev D y P) (-r * n) := by
  rw [w265810]
  have hf : ∀ p : ι × List (Fin τ), v.w961495 (w107538 D p.2 (y p.1)) ⌈-r * p.2.length⌉ := by
    intro p
    have := hy p.1 p.2
    rw [w265810] at this
    simpa using this
  rw [ev, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine w877358.w961495.v078602 fun d hd => ?_
  have hw := h (MvPolynomial.mem_support_iff.1 hd)
  have h1 := (v.w133803 (P.coeff d)).mul (w877358.w961495.v227210 (s := d.support)
    (u := fun i => w107538 D i.2 (y i.1) ^ d i) (n := fun i => (d i : ℤ) * ⌈-r * i.2.length⌉)
    fun i _ => (hf i).pow (d i))
  refine h1.mono ?_
  rw [zero_add, Int.ceil_le, ← hw, Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 := Int.le_ceil (-r * (i.2.length : ℝ))
  have h0 : (0 : ℝ) ≤ d i := Nat.cast_nonneg _
  rw [show -r * ((d i : ℝ) * (i.2.length : ℝ)) = (d i : ℝ) * (-r * i.2.length) by ring]
  exact mul_le_mul_of_nonneg_left h2 h0
end

def w611616 (t i : ℕ) : Type := {α : Fin t →₀ ℕ // α.degree ≤ i}
instance (t i : ℕ) : Fintype (w611616 t i) := Set.Finite.fintype (Finsupp.finite_of_degree_le i)
open Classical in
def w942977 {t i : ℕ} (D : Fin t → Derivation k K K) (g : w611616 t i → K) : K :=
  (Matrix.of fun α β : w611616 t i => w107538 D α.1.toMultiset.toList (g β)).det
theorem w684689 {t : ℕ} (D : Fin t → Derivation k K K) (h : w469112 D) (α : Fin t →₀ ℕ) (a : Fin t) (y : K) :
    w107538 D (α + Finsupp.single a 1).toMultiset.toList y = D a (w107538 D α.toMultiset.toList y) := by
  have hp : ((α + Finsupp.single a 1).toMultiset.toList).Perm (a :: α.toMultiset.toList) := by
    rw [← Multiset.coe_eq_coe, Multiset.coe_toList, ← Multiset.cons_coe, Multiset.coe_toList,
      Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_smul, add_comm, Multiset.singleton_add]
  rw [w168873 h hp]
  rfl

theorem w747742 {t : ℕ} (α : Fin t →₀ ℕ) (a : Fin t) : α < α + Finsupp.single a 1 := by
  rw [Finsupp.lt_def]
  exact ⟨le_self_add, a, by simp⟩

theorem w469470 {t : ℕ} (γ α : Fin t →₀ ℕ) (a : Fin t) (h : γ < α) :
    γ + Finsupp.single a 1 < α + Finsupp.single a 1 := by
  rw [Finsupp.lt_def] at h ⊢
  obtain ⟨h1, j, hj⟩ := h
  refine ⟨add_le_add h1 le_rfl, j, ?_⟩
  simp only [Finsupp.add_apply]
  omega

theorem w130596 {t : ℕ} (D : Fin t → Derivation k K K) (h : w469112 D) (a : Fin t) (α : Fin t →₀ ℕ) (G : K → K)
    (hG : G ∈ Submodule.span K {f : K → K | ∃ γ < α, f = fun y => w107538 D γ.toMultiset.toList y}) :
    (fun y => D a (G y)) ∈ Submodule.span K
      {f : K → K | ∃ γ < α + Finsupp.single a 1, f = fun y => w107538 D γ.toMultiset.toList y} := by
  induction hG using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨γ, hγ, rfl⟩ := hf
    apply Submodule.subset_span
    refine ⟨γ + Finsupp.single a 1, w469470 γ α a hγ, ?_⟩
    funext y
    rw [w684689 D h]
  | zero =>
    have e : (fun y => D a ((0 : K → K) y)) = 0 := by
      funext y
      simp
    rw [e]
    exact zero_mem _
  | add f g _ _ hf hg =>
    have e : (fun y => D a ((f + g) y)) = (fun y => D a (f y)) + (fun y => D a (g y)) := by
      funext y
      simp
    rw [e]
    exact add_mem hf hg
  | smul c f hf ih =>
    have e : (fun y => D a ((c • f) y)) = c • (fun y => D a (f y)) + D a c • f := by
      funext y
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Derivation.leibniz]
      ring
    rw [e]
    refine add_mem (Submodule.smul_mem _ _ ih) (Submodule.smul_mem _ _ ?_)
    refine Submodule.span_mono ?_ hf
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨γ, hγ.trans (w747742 α a), rfl⟩

theorem w969981 {t : ℕ} (D : Fin t → Derivation k K K) (h : w469112 D) (x : K) (α : Fin t →₀ ℕ) :
    (fun y => w107538 D α.toMultiset.toList (x * y) - x * w107538 D α.toMultiset.toList y) ∈
      Submodule.span K {f : K → K | ∃ γ < α, f = fun y => w107538 D γ.toMultiset.toList y} := by
  suffices H : ∀ m : Multiset (Fin t), (fun y => w107538 D (Multiset.toFinsupp m).toMultiset.toList (x * y) -
      x * w107538 D (Multiset.toFinsupp m).toMultiset.toList y) ∈ Submodule.span K
        {f : K → K | ∃ γ < Multiset.toFinsupp m, f = fun y => w107538 D γ.toMultiset.toList y} by
    simpa using H α.toMultiset
  intro m
  induction m using Multiset.induction_on with
  | empty =>
    have e : (fun y => w107538 D (Multiset.toFinsupp (0 : Multiset (Fin t))).toMultiset.toList (x * y) -
        x * w107538 D (Multiset.toFinsupp (0 : Multiset (Fin t))).toMultiset.toList y) = 0 := by
      funext y
      simp [w107538]
    rw [e]
    exact zero_mem _
  | cons a m ih =>
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, add_comm]
    have e : (fun y => w107538 D (Multiset.toFinsupp m + Finsupp.single a 1).toMultiset.toList (x * y) -
        x * w107538 D (Multiset.toFinsupp m + Finsupp.single a 1).toMultiset.toList y) =
        (fun y => D a ((fun y => w107538 D (Multiset.toFinsupp m).toMultiset.toList (x * y) -
          x * w107538 D (Multiset.toFinsupp m).toMultiset.toList y) y)) +
        D a x • (fun y => w107538 D (Multiset.toFinsupp m).toMultiset.toList y) := by
      funext y
      simp only [w684689 D h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sub, Derivation.leibniz]
      ring
    rw [e]
    exact add_mem (w130596 D h a _ _ ih)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, w747742 _ a, rfl⟩))

theorem w234491 {t i : ℕ} (D : Fin t → Derivation k K K) (h : w469112 D) (x : K) (α : w611616 t i) :
    ∃ c : w611616 t i → K, ∀ y, w107538 D α.1.toMultiset.toList (x * y) = x * w107538 D α.1.toMultiset.toList y +
      ∑ γ, c γ * (if γ.1 < α.1 then w107538 D γ.1.toMultiset.toList y else 0) := by
  classical
  have hm := w969981 D h x α.1
  have hs : Submodule.span K {f : K → K | ∃ γ < α.1, f = fun y => w107538 D γ.toMultiset.toList y} ≤
      Submodule.span K (Set.range fun γ : w611616 t i => fun y => if γ.1 < α.1 then w107538 D γ.1.toMultiset.toList y else 0) := by
    apply Submodule.span_mono
    rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨⟨γ, (Finsupp.degree_mono hγ.le).trans α.2⟩, ?_⟩
    funext y
    simp [hγ]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hs hm)
  refine ⟨c, fun y => ?_⟩
  have := congrFun hc y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [this]
  ring

theorem w518284 {t i : ℕ} {D : Fin t → Derivation k K K} (h : w469112 D) (x : K) (g : w611616 t i → K) :
    w942977 D (fun β => x * g β) = x ^ Fintype.card (w611616 t i) * w942977 D g := by
  classical
  choose c hc using w234491 D h x
  let L : Matrix (w611616 t i) (w611616 t i) K := fun α γ => (if γ.1 < α.1 then c α γ else 0) + (if γ = α then x else 0)
  have hM : (Matrix.of fun α β : w611616 t i => w107538 D α.1.toMultiset.toList (x * g β)) =
      L * Matrix.of fun α β : w611616 t i => w107538 D α.1.toMultiset.toList (g β) := by
    ext α β
    rw [Matrix.mul_apply, Matrix.of_apply, hc α (g β)]
    simp only [Matrix.of_apply, L, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun γ _ => ?_
    split_ifs <;> simp
  have w557112 : L.det = x ^ Fintype.card (w611616 t i) := by
    have hinj : Function.Injective fun α : w611616 t i => (toLex (⇑α.1 : Fin t → ℕ)) := by
      intro a b hab
      exact Subtype.ext (DFunLike.coe_injective (toLex.injective hab))
    let _ : LinearOrder (w611616 t i) := LinearOrder.lift' _ hinj
    have hL : L.IsLowerTriangular := by
      intro α γ hαγ
      have hlt : α < γ := hαγ
      have n1 : ¬ γ = α := by
        rintro rfl
        exact lt_irrefl _ hlt
      have w570428 : ¬ γ.1 < α.1 := by
        intro w695666
        have h2 : (toLex (⇑γ.1 : Fin t → ℕ)) < toLex (⇑α.1 : Fin t → ℕ) := by
          apply Pi.toLex_strictMono
          rw [Finsupp.lt_def] at w695666
          exact Pi.lt_def.2 ⟨fun j => w695666.1 j, w695666.2⟩
        have h3 : γ < α := h2
        exact lt_asymm hlt h3
      simp [L, n1, w570428]
    have e2 : ∏ α, L α α = x ^ Fintype.card (w611616 t i) := by
      simp [L]
    convert (Matrix.det_of_isLowerTriangular L hL).trans e2 using 2
  unfold w942977
  rw [hM, Matrix.det_mul, w557112]
theorem w798561 (v : w877358 k K) (g : K) (x : ℝ) : w553789 v g x ↔ v.w961495 g ⌈x⌉ := by
  rw [w877358.w520643, w553789, Int.ceil_le]

theorem w832717 {n : Type} [Fintype n] [DecidableEq n] (v : w877358 k K) (M : Matrix n n K) (m : ℤ)
    (h : ∀ a b, v.w961495 (M a b) m) : v.w961495 M.det (Fintype.card n * m) := by
  rw [Matrix.det_apply]
  apply w877358.w961495.v078602
  intro σ _
  have hp : v.w961495 (∏ i, M (σ i) i) (∑ _i : n, m) := w877358.w961495.v227210 fun i _ => h _ _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact hp.v480196

theorem w096473 {t : ℕ} (α : Fin t →₀ ℕ) : α.toMultiset.toList.length = α.degree := by
  simp [Finsupp.degree, Finsupp.card_toMultiset, Finsupp.sum]
  rfl

theorem w117028 {t i : ℕ} {D : Fin t → Derivation k K K} {v : w877358 k K} {r c : ℝ} (hr : 0 ≤ r) {g : w611616 t i → K}
    (hg : ∀ β, w022940 v D r c (g β)) : w553789 v (w942977 D g) (-(c + r * i) * Fintype.card (w611616 t i)) := by
  classical
  rw [w798561]
  have hd := w832717 v (Matrix.of fun α β : w611616 t i => w107538 D α.1.toMultiset.toList (g β)) ⌈-c - r * i⌉
    (by
      intro a b
      have h1 := (w798561 v _ _).1 (hg b a.1.toMultiset.toList)
      refine h1.mono (Int.ceil_mono ?_)
      rw [w096473]
      have : (a.1.degree : ℝ) ≤ i := by exact_mod_cast a.2
      nlinarith)
  unfold w942977
  convert hd.mono ?_
  rw [Int.ceil_le]
  push_cast
  have := Int.le_ceil (-c - r * (i : ℝ))
  have hc : (0 : ℝ) ≤ Fintype.card (w611616 t i) := by positivity
  nlinarith
theorem w937844 (t : ℕ) (A : Matrix (Fin t) (Fin t) K) (l : List (Fin t)) :
    ((l.map fun a => ∑ b, C (A a b) * X b).prod).IsHomogeneous l.length := by
  induction l with
  | nil => simpa using MvPolynomial.isHomogeneous_one (Fin t) K
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    exact (MvPolynomial.IsHomogeneous.sum _ _ 1 fun b _ => MvPolynomial.isHomogeneous_C_mul_X _ _).mul ih

theorem w472169 (t : ℕ) (α : Fin t →₀ ℕ) : α.toMultiset.toList.length = α.degree := by
  rw [Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.degree_apply, Finsupp.sum]
  rfl

theorem w041414 (t : ℕ) (y : (Fin t →₀ ℕ) → K) (p : MvPolynomial (Fin t) K) (s : Finset (Fin t →₀ ℕ))
    (hs : p.support ⊆ s) : ∑ γ ∈ p.support, p.coeff γ * y γ = ∑ γ ∈ s, p.coeff γ * y γ := by
  refine Finset.sum_subset hs fun γ _ hγ => ?_
  rw [MvPolynomial.notMem_support_iff.1 hγ, zero_mul]

theorem w167726 (t : ℕ) (y : (Fin t →₀ ℕ) → K) (p q : MvPolynomial (Fin t) K) :
    ∑ γ ∈ (p + q).support, (p + q).coeff γ * y γ =
      ∑ γ ∈ p.support, p.coeff γ * y γ + ∑ γ ∈ q.support, q.coeff γ * y γ := by
  classical
  rw [w041414 t y (p + q) (p.support ∪ q.support) MvPolynomial.support_add,
    w041414 t y p (p.support ∪ q.support) Finset.subset_union_left,
    w041414 t y q (p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [MvPolynomial.coeff_add, add_mul]

theorem w203939 (t : ℕ) (y : (Fin t →₀ ℕ) → K) (β : Type) (s : Finset β) (f : β → MvPolynomial (Fin t) K) :
    ∑ γ ∈ (∑ j ∈ s, f j).support, (∑ j ∈ s, f j).coeff γ * y γ =
      ∑ j ∈ s, ∑ γ ∈ (f j).support, (f j).coeff γ * y γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, w167726, ih]

theorem w455024 (t : ℕ) (y : (Fin t →₀ ℕ) → K) (δ : Fin t →₀ ℕ) (c : K) :
    ∑ γ ∈ (monomial δ c).support, (monomial δ c).coeff γ * y γ = c * y δ := by
  classical
  rw [w041414 t y _ {δ} MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

theorem w362233 (t : ℕ) (c : Fin t → K) (R : MvPolynomial (Fin t) K) (n : ℕ)
    (hR : ∀ γ : Fin t →₀ ℕ, n ≤ γ.degree → R.coeff γ = 0) (γ : Fin t →₀ ℕ) (hγ : n + 1 ≤ γ.degree) :
    ((∑ b, C (c b) * X b) * R).coeff γ = 0 := by
  classical
  rw [Finset.sum_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_mul']
  split_ifs with hb
  · have h1 : Finsupp.single b 1 ≤ γ := by
      rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hb)
    have := congrArg Finsupp.degree (tsub_add_cancel_of_le h1)
    rw [map_add, Finsupp.degree_single] at this
    rw [hR _ (by omega), mul_zero]
  · rw [mul_zero]

theorem w943508 (t : ℕ) (D' : Fin t → Derivation k K K) (h' : w469112 D') (γ : Fin t →₀ ℕ) (b : Fin t) (x : K) :
    w107538 D' (Finsupp.single b 1 + γ).toMultiset.toList x = D' b (w107538 D' γ.toMultiset.toList x) := by
  have hp : ((Finsupp.single b 1 + γ).toMultiset.toList).Perm (b :: γ.toMultiset.toList) := by
    rw [← Multiset.coe_eq_coe]
    simp [Finsupp.toMultiset_add, Finsupp.toMultiset_single]
    rw [← Multiset.cons_coe, Multiset.coe_toList]
  rw [w168873 h' hp]
  rfl

theorem w489919 (t i : ℕ) (y : (Fin t →₀ ℕ) → K) (p : MvPolynomial (Fin t) K)
    (hp : ∀ γ : Fin t →₀ ℕ, i + 1 ≤ γ.degree → p.coeff γ = 0) :
    ∑ γ ∈ p.support, p.coeff γ * y γ = ∑ γ : w611616 t i, p.coeff γ.1 * y γ.1 := by
  classical
  rw [w041414 t y p ((Finset.univ : Finset (w611616 t i)).map
    ⟨fun γ : w611616 t i => γ.1, Subtype.val_injective⟩), Finset.sum_map]
  · rfl
  · intro γ hγ
    rw [Finset.mem_map]
    refine ⟨⟨γ, ?_⟩, Finset.mem_univ _, rfl⟩
    by_contra hc
    exact MvPolynomial.mem_support_iff.1 hγ (hp γ (by omega))

theorem w238673 (t : ℕ) (D D' : Fin t → Derivation k K K) (h' : w469112 D') (E : Subfield K) (u : Fin t → K)
    (hE : ∀ a, ∀ x ∈ E, D' a x ∈ E ∧ D a x = ∑ b, D a (u b) * D' b x) (l : List (Fin t)) :
    ∃ P : MvPolynomial (Fin t) K, (∀ γ : Fin t →₀ ℕ, l.length + 1 ≤ γ.degree → P.coeff γ = 0) ∧
      (∀ γ : Fin t →₀ ℕ, l.length ≤ γ.degree → P.coeff γ = ((l.map fun a => ∑ b, C (D a (u b)) * X b).prod).coeff γ) ∧
      ∀ x ∈ E, w107538 D l x = ∑ γ ∈ P.support, P.coeff γ * w107538 D' γ.toMultiset.toList x := by
  classical
  induction l with
  | nil =>
    refine ⟨1, fun γ hγ => ?_, fun γ _ => by simp, fun x _ => ?_⟩
    · rw [MvPolynomial.coeff_one, if_neg]
      rintro rfl
      simp at hγ
    · rw [MvPolynomial.support_one, Finset.sum_singleton, MvPolynomial.coeff_one, if_pos rfl, one_mul]
      simp [w107538]
  | cons a l ih =>
    obtain ⟨P, h1, h2, h3⟩ := ih
    have hQ : ∀ δ, (∑ γ ∈ P.support, monomial γ (D a (P.coeff γ))).coeff δ = D a (P.coeff δ) := by
      intro δ
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]
    refine ⟨(∑ γ ∈ P.support, monomial γ (D a (P.coeff γ))) + (∑ b, C (D a (u b)) * X b) * P,
      fun γ hγ => ?_, fun γ hγ => ?_, fun x hx => ?_⟩
    · rw [List.length_cons] at hγ
      rw [MvPolynomial.coeff_add, hQ, h1 γ (by omega), map_zero, zero_add]
      exact w362233 t _ P (l.length + 1) h1 γ hγ
    · rw [List.length_cons] at hγ
      rw [List.map_cons, List.prod_cons, MvPolynomial.coeff_add, hQ, h1 γ hγ, map_zero, zero_add]
      have := w362233 t (fun b => D a (u b)) (P - (l.map fun a => ∑ b, C (D a (u b)) * X b).prod) l.length
        (fun δ hδ => by rw [MvPolynomial.coeff_sub, h2 δ hδ, sub_self]) γ hγ
      rw [mul_sub, MvPolynomial.coeff_sub, sub_eq_zero] at this
      exact this
    · have hy : ∀ l' : List (Fin t), w107538 D' l' x ∈ E := by
        intro l'
        induction l' with
        | nil => exact hx
        | cons b l' ihl => exact (hE b _ ihl).1
      have hP' : (∑ γ ∈ P.support, monomial γ (D a (P.coeff γ))) + (∑ b, C (D a (u b)) * X b) * P =
          ∑ γ ∈ P.support, (monomial γ (D a (P.coeff γ)) +
            ∑ b, monomial (Finsupp.single b 1 + γ) (D a (u b) * P.coeff γ)) := by
        rw [Finset.sum_add_distrib]
        congr 1
        conv_lhs => rw [MvPolynomial.as_sum P, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hP', w203939]
      show D a (w107538 D l x) = _
      rw [h3 x hx, map_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [w167726, w455024, w203939]
      simp only [w455024, w943508 t D' h']
      rw [Derivation.leibniz, (hE a _ (hy _)).2, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun b _ => ?_
        ring

open Classical in
theorem w073152 (t i : ℕ) (A : Matrix (Fin t) (Fin t) K) (P : List (Fin t) → MvPolynomial (Fin t) K)
    (h1 : ∀ (l : List (Fin t)) (γ : Fin t →₀ ℕ), l.length + 1 ≤ γ.degree → (P l).coeff γ = 0)
    (h2 : ∀ (l : List (Fin t)) (γ : Fin t →₀ ℕ), l.length ≤ γ.degree → (P l).coeff γ = ((l.map fun a => ∑ b, C (A a b) * X b).prod).coeff γ) :
    (Matrix.of fun α γ : w611616 t i => (P α.1.toMultiset.toList).coeff γ.1).det = (Matrix.of fun α γ : w611616 t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C (A a b) * X b).prod).coeff γ.1).det := by
  have hl : ∀ α : w611616 t i, α.1.toMultiset.toList.length = α.1.degree := fun α => w472169 t α.1
  have hN : (Matrix.of fun α γ : w611616 t i => (P α.1.toMultiset.toList).coeff γ.1).BlockTriangular
      (fun α => OrderDual.toDual α.1.degree) := by
    intro α γ hlt
    change OrderDual.toDual γ.1.degree < OrderDual.toDual α.1.degree at hlt
    have hlt' : α.1.degree < γ.1.degree := OrderDual.toDual_lt_toDual.1 hlt
    simp only [Matrix.of_apply]
    apply h1
    rw [hl]
    omega
  have hS : (Matrix.of fun α γ : w611616 t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C (A a b) * X b).prod).coeff γ.1).BlockTriangular (fun α => OrderDual.toDual α.1.degree) := by
    intro α γ hlt
    change OrderDual.toDual γ.1.degree < OrderDual.toDual α.1.degree at hlt
    have hlt' : α.1.degree < γ.1.degree := OrderDual.toDual_lt_toDual.1 hlt
    simp only [Matrix.of_apply]
    apply (w937844 t A _).coeff_eq_zero
    rw [hl]
    omega
  rw [hN.det, hS.det]
  refine Finset.prod_congr rfl fun a _ => ?_
  congr 1
  ext x y
  have hx := x.2
  have hy := y.2
  change OrderDual.toDual x.1.1.degree = a at hx
  change OrderDual.toDual y.1.1.degree = a at hy
  have hxy : x.1.1.degree = y.1.1.degree := OrderDual.toDual.injective (hx.trans hy.symm)
  simp only [Matrix.toSquareBlock_def, Matrix.of_apply]
  apply h2
  rw [hl]
  omega

theorem w308032 (t : ℕ) (γ : Fin t →₀ ℕ) :
    ((γ.toMultiset.toList.map fun a => (X a : MvPolynomial (Fin t) K)).prod) = monomial γ 1 := by
  have h1 : (γ.toMultiset.toList.map fun a => (X a : MvPolynomial (Fin t) K)).prod =
      ((Finsupp.toMultiset γ).map fun a => (X a : MvPolynomial (Fin t) K)).prod := by
    conv_rhs => rw [← Multiset.coe_toList (Finsupp.toMultiset γ)]
    rw [Multiset.map_coe, Multiset.prod_coe]
  rw [h1]
  clear h1
  induction γ using Finsupp.induction with
  | zero => simp
  | single_add a n f ha hn ih =>
    rw [map_add, Multiset.map_add, Multiset.prod_add, ih, Finsupp.toMultiset_single, Multiset.map_nsmul,
      Multiset.map_singleton, Multiset.prod_nsmul, Multiset.prod_singleton, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

theorem w432985 (t : ℕ) (A B : Matrix (Fin t) (Fin t) K) (l : List (Fin t)) :
    aeval (fun a => ∑ b, C (A a b) * X b) ((l.map fun a => ∑ b, C (B a b) * X b).prod) =
      ((l.map fun a => ∑ b, C ((B * A) a b) * X b).prod) := by
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply, map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply, algebraMap_eq,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← C_mul]

theorem w576117 (t i : ℕ) (p : MvPolynomial (Fin t) K)
    (hp : ∀ δ : Fin t →₀ ℕ, i < δ.degree → p.coeff δ = 0) :
    p = ∑ γ : w611616 t i, monomial γ.1 (p.coeff γ.1) := by
  classical
  ext δ
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hδ : δ.degree ≤ i
  · symm
    let w331914 : w611616 t i := Subtype.mk δ hδ
    refine (Finset.sum_eq_single w331914 ?_ ?_).trans ?_
    · intro γ _ w713276
      have h : ¬ γ.1 = δ := fun h => w713276 (Subtype.ext h)
      simp [h]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · show (if δ = δ then p.coeff δ else 0) = p.coeff δ
      simp
  · rw [hp δ (not_le.mp hδ)]
    symm
    apply Finset.sum_eq_zero
    intro γ _
    have h : ¬ γ.1 = δ := by
      rintro rfl
      exact hδ γ.2
    simp [h]

open Classical in
theorem w141095 (t i : ℕ) (A B : Matrix (Fin t) (Fin t) K) :
    (Matrix.of fun α γ : w611616 t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C ((B * A) a b) * X b).prod).coeff γ.1) = (Matrix.of fun α γ : w611616 t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C ((B) a b) * X b).prod).coeff γ.1) * (Matrix.of fun α γ : w611616 t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C ((A) a b) * X b).prod).coeff γ.1) := by
  ext α δ
  simp only [Matrix.of_apply]
  rw [← w432985 t A B, Matrix.mul_apply]
  simp only [Matrix.of_apply]
  have hp : ∀ δ : Fin t →₀ ℕ, i < δ.degree →
      ((α.1.toMultiset.toList.map fun a => ∑ b, C (B a b) * X b).prod).coeff δ = 0 := by
    intro δ hδ
    apply (w937844 t B _).coeff_eq_zero
    rw [w472169]
    have := α.2
    omega
  conv_lhs => rw [w576117 t i _ hp]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [show ∀ c : K, (monomial γ.1 c : MvPolynomial (Fin t) K) = C c * monomial γ.1 1 from
    fun c => by rw [C_mul_monomial, mul_one]]
  rw [map_mul, aeval_C, algebraMap_eq, coeff_C_mul, ← w308032, map_list_prod, List.map_map]
  congr 3
  simp [Function.comp_def]

open Classical in
theorem w935944 (t i : ℕ) : (Matrix.of fun α γ : w611616 t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C (((1 : Matrix (Fin t) (Fin t) K)) a b) * X b).prod).coeff γ.1) = 1 := by
  have hL : (fun a => ∑ b, C ((1 : Matrix (Fin t) (Fin t) K) a b) * X b) = fun a => (X a : MvPolynomial (Fin t) K) := by
    funext a
    simp [Matrix.one_apply]
  ext α γ
  simp only [Matrix.of_apply]
  rw [hL, w308032, coeff_monomial, Matrix.one_apply]
  by_cases h : α = γ
  · have h' : α.1 = γ.1 := congrArg Subtype.val h
    simp [h, h']
  · have h' : ¬ α.1 = γ.1 := fun e => h (Subtype.ext e)
    simp [h, h']

open Classical in
theorem w645992 (t i : ℕ) (A : Matrix (Fin t) (Fin t) K) (hA : A.det ≠ 0) : (Matrix.of fun α γ : w611616 t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C (A a b) * X b).prod).coeff γ.1).det ≠ 0 := by
  have hmul := w141095 t i A A⁻¹
  rw [Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), w935944] at hmul
  intro h0
  have := congrArg Matrix.det hmul
  rw [Matrix.det_one, Matrix.det_mul, h0, mul_zero] at this
  exact one_ne_zero this

theorem w847255 (t : ℕ) (v : w877358 k K) (b₀ : Fin t) (p q : MvPolynomial (Fin t) K)
    (hp : ∀ γ : Fin t →₀ ℕ, v.w961495 (p.coeff γ) (γ b₀)) (hq : ∀ γ : Fin t →₀ ℕ, v.w961495 (q.coeff γ) (γ b₀)) :
    ∀ γ : Fin t →₀ ℕ, v.w961495 ((p * q).coeff γ) (γ b₀) := by
  classical
  intro γ
  rw [MvPolynomial.coeff_mul]
  refine w877358.w961495.v078602 fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have e : ((γ b₀ : ℕ) : ℤ) = (x.1 b₀ : ℤ) + (x.2 b₀ : ℤ) := by rw [← hx]; simp
  rw [e]
  exact (hp x.1).mul (hq x.2)

theorem w878074 (t : ℕ) (v : w877358 k K) (A : Matrix (Fin t) (Fin t) K) (b₀ : Fin t)
    (h0 : ∀ a b, v.w961495 (A a b) 0) (h1 : ∀ a, v.w961495 (A a b₀) 1) (a : Fin t) :
    ∀ γ : Fin t →₀ ℕ, v.w961495 ((∑ b, C (A a b) * X b).coeff γ) (γ b₀) := by
  classical
  intro γ
  rw [MvPolynomial.coeff_sum]
  refine w877358.w961495.v078602 fun b _ => ?_
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  split_ifs with hb
  · subst hb
    rw [mul_one]
    by_cases w917417 : b = b₀
    · subst w917417
      simpa using h1 a
    · simpa [Finsupp.single_apply, w917417] using h0 a b
  · simp

theorem w599307 (t : ℕ) (v : w877358 k K) (A : Matrix (Fin t) (Fin t) K) (b₀ : Fin t)
    (h0 : ∀ a b, v.w961495 (A a b) 0) (h1 : ∀ a, v.w961495 (A a b₀) 1) (l : List (Fin t)) :
    ∀ γ : Fin t →₀ ℕ, v.w961495 (((l.map fun a => ∑ b, C (A a b) * X b).prod).coeff γ) (γ b₀) := by
  classical
  induction l with
  | nil =>
    intro γ
    simp only [List.map_nil, List.prod_nil, MvPolynomial.coeff_one]
    split_ifs with hγ
    · subst hγ
      simpa using v.w520859
    · simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact w847255 t v b₀ _ _ (w878074 t v A b₀ h0 h1 a) ih

open Classical in
theorem w750116 (t i : ℕ) (v : w877358 k K) (A : Matrix (Fin t) (Fin t) K) (b₀ : Fin t)
    (h0 : ∀ a b, v.w961495 (A a b) 0) (h1 : ∀ a, v.w961495 (A a b₀) 1) : v.w961495 (Matrix.of fun α γ : w611616 t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C (A a b) * X b).prod).coeff γ.1).det (∑ γ : w611616 t i, (γ.1 b₀ : ℤ)) := by
  rw [Matrix.det_apply']
  refine w877358.w961495.v078602 fun σ _ => ?_
  have hε : v.w961495 (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h]; simpa using v.w520859
    · rw [h]; simpa using v.w520859.v480196
  have hp : v.w961495 (∏ γ : w611616 t i, (Matrix.of fun α γ : w611616 t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C (A a b) * X b).prod).coeff γ.1) (σ γ) γ) (∑ γ : w611616 t i, (γ.1 b₀ : ℤ)) :=
    w877358.w961495.v227210 (n := fun γ : w611616 t i => (γ.1 b₀ : ℤ)) fun γ _ => by
      simp only [Matrix.of_apply]
      exact w599307 t v A b₀ h0 h1 _ γ.1
  simpa using hε.mul hp

theorem w542029 (t : ℕ) (γ : Fin t →₀ ℕ) (b : Fin t) (n : ℕ) :
    (γ.update b n).degree + γ b = γ.degree + n := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.coe_update,
    Finset.sum_update_of_mem (Finset.mem_univ b), ← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
  rw [Finset.sdiff_singleton_eq_erase]
  ring

theorem w385218 (t : ℕ) (γ : Fin t →₀ ℕ) (b : Fin t) : γ b ≤ γ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)

theorem w987656 (t i : ℕ) (b : Fin t) :
    ∑ γ : w611616 t i, γ.1 b = ∑ γ : w611616 t i, (i - γ.1.degree) := by
  have w795580 : ∀ γ : w611616 t i, ((γ.1.update b (i - γ.1.degree)).degree ≤ i) := by
    intro γ
    have h1 := w542029 t γ.1 b (i - γ.1.degree)
    have h2 : γ.1.degree ≤ i := γ.2
    omega
  let f : w611616 t i → w611616 t i := fun γ => ⟨γ.1.update b (i - γ.1.degree), w795580 γ⟩
  have hf : Function.Involutive f := by
    intro γ
    apply Subtype.ext
    ext c
    by_cases hc : c = b
    · subst hc
      simp only [f, Finsupp.update_apply, ite_true]
      have h1 := w542029 t γ.1 c (i - γ.1.degree)
      have h2 : γ.1.degree ≤ i := γ.2
      have h3 := w385218 t γ.1 c
      omega
    · simp [f, Finsupp.update_apply, hc]
  rw [← Equiv.sum_comp hf.toPerm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  show (f γ).1 b = i - γ.1.degree
  simp [f, Finsupp.update_apply]

theorem w034073 (t i : ℕ) (b₀ : Fin t) : (t + 1) * ∑ γ : w611616 t i, γ.1 b₀ = i * Fintype.card (w611616 t i) := by
  have w264725 : ∑ b : Fin t, ∑ γ : w611616 t i, γ.1 b = ∑ γ : w611616 t i, γ.1.degree := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun γ _ => (Finsupp.degree_eq_sum γ.1).symm
  simp only [w987656 t i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at w264725 ⊢
  rw [add_mul, w264725, one_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun γ _ => Nat.add_sub_of_le (γ.2 : γ.1.degree ≤ i)]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

theorem w743385 {t i : ℕ} {D D' : Fin t → Derivation k K K} (h : w469112 D) (h' : w469112 D') (E : Subfield K) (u : Fin t → K)
    (hE : ∀ a, ∀ x ∈ E, D' a x ∈ E ∧ D a x = ∑ b, D a (u b) * D' b x) : ∃ M : K,
    (∀ g : w611616 t i → K, (∀ β, g β ∈ E) → w942977 D g = M * w942977 D' g) ∧ (v511422 D u ≠ 0 → M ≠ 0) ∧
    ∀ (v : w877358 k K) (b₀), (∀ a b, v.w961495 (D a (u b)) 0) → (∀ a, v.w961495 (D a (u b₀)) 1) →
      w553789 v M (i * Fintype.card (w611616 t i) / (t + 1)) := by
  classical
  choose P hP1 hP2 w169846 using w238673 t D D' h' E u hE
  have w557112 := w073152 t i (Matrix.of fun a b => D a (u b)) P hP1 (fun l γ hγ => by rw [hP2 l γ hγ]; rfl)
  refine ⟨(Matrix.of fun α γ : w611616 t i => (P α.1.toMultiset.toList).coeff γ.1).det, fun g hg => ?_, fun hj => ?_,
    fun v b₀ h0 h1 => ?_⟩
  · unfold w942977
    rw [← Matrix.det_mul]
    congr 1
    ext α β
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [w169846 _ _ (hg β), w489919 t i (fun γ => w107538 D' γ.toMultiset.toList (g β))]
    intro γ hγ
    have := α.2
    exact hP1 _ γ (by rw [w472169]; omega)
  · rw [w557112]
    exact w645992 t i (Matrix.of fun a b => D a (u b)) hj
  · rw [w557112]
    have w112245 := w750116 t i v (Matrix.of fun a b => D a (u b)) b₀ h0 h1
    have hs := w034073 t i b₀
    unfold w553789
    rcases v.w520643.1 w112245 with h | h
    · exact Or.inl h
    · right
      have hs' : ((∑ γ : w611616 t i, γ.1 b₀ : ℕ) : ℝ) = (i : ℝ) * Fintype.card (w611616 t i) / (t + 1) := by
        have hc : ((t : ℝ) + 1) * ((∑ γ : w611616 t i, γ.1 b₀ : ℕ) : ℝ) = (i : ℝ) * (Fintype.card (w611616 t i) : ℝ) := by
          exact_mod_cast hs
        rw [eq_div_iff (by positivity)]
        linarith
      have h' := (Int.cast_le (R := ℝ)).2 h
      push_cast at h' hs'
      linarith

end
end w955610
