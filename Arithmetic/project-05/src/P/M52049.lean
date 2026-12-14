module
public import P.M77372
public import P.M34581
public import P.M36917
public import P.M98637
public import P.M09180

@[expose] public section

noncomputable section
namespace w387988.w430892.w090191
open w439130 w439130.V w439130.V.w618655 w439130.V.w618655.w798481 w351061 NumberField Height MvPolynomial Module Filter

private theorem w692499 {σ : Type} (H : MvPolynomial σ ℤ) :
    ∀ᶠ g in atTop, v992012 g H := by
  filter_upwards [eventually_ge_atTop H.totalDegree,
    eventually_ge_atTop (∑ a ∈ H.support, (H.coeff a).natAbs)] with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

private theorem w998951 (σ : Type) [Finite σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | v992012 e H}.Finite := by
  classical
  let mon : (σ → Fin (e + 1)) → σ →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have w295639 : ∀ H : MvPolynomial σ ℤ, v992012 e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩,
      Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial σ ℤ, v992012 e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e :=
    fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine Set.Finite.of_injOn (f := fun H v => H.coeff (mon v))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H hH v _ => ?_)
    (fun H hH H' w837062 h => ?_) (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · have := hcoeff H hH (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := w295639 H hH a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := w295639 H' w837062 a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

private theorem w306334 {K ι : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (y : K) :
    ∃ a b : MvPolynomial ι ℤ, aeval x b ≠ 0 ∧ aeval x b * y = aeval x a := by
  have hle : IntermediateField.adjoin ℚ (Set.range x) ≤
      (Subfield.closure (Set.range x)).toIntermediateField
        fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q :=
    IntermediateField.adjoin_le_iff.2 Subfield.subset_closure
  obtain ⟨r, hr, s, hs, rfl⟩ :=
    Subfield.mem_closure_iff.1 (hle (hx ▸ IntermediateField.mem_top (x := y)))
  have w724196 : ∀ w ∈ Subring.closure (Set.range x), ∃ a : MvPolynomial ι ℤ, aeval x a = w :=
    fun w hw => by
    have : w ∈ Algebra.adjoin ℤ (Set.range x) := by rw [Algebra.adjoin_int]; exact hw
    rwa [Algebra.adjoin_range_eq_range_aeval] at this
  obtain ⟨a, rfl⟩ := w724196 r hr
  obtain ⟨b, rfl⟩ := w724196 s hs
  by_cases hb : aeval x b = 0
  · exact ⟨0, 1, by simp, by simp [hb]⟩
  · exact ⟨a, b, hb, mul_div_cancel₀ _ hb⟩

private theorem w909998 {K ι : Type} [Field K] [CharZero K]
    (D : Derivation ℚ K K) {z : ι → K} (hz : ∀ i, D (z i) = 0) {y : K}
    (hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range z)) y) : D y = 0 := by
  set L := IntermediateField.adjoin ℚ (Set.range z)
  have hL : ∀ c : L, D (c : K) = 0 := fun ⟨c, hc⟩ => by
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hz i
    | algebraMap q => exact D.map_algebraMap q
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  have key : ∀ p : Polynomial L,
      D (Polynomial.aeval y p) = Polynomial.aeval y (Polynomial.derivative p) * D y := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.derivative_add, map_add, add_mul]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
        IntermediateField.algebraMap_apply, hL c, Polynomial.derivative_monomial,
        Polynomial.aeval_monomial]
      simp only [smul_eq_mul, mul_zero, add_zero, map_mul, map_natCast,
        IntermediateField.algebraMap_apply]
      ring
  have h := key (minpoly L y)
  rw [minpoly.aeval, map_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_left
    ((minpoly.irreducible hy.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval L y))

private theorem w131308 {K ι : Type} [Field K] [CharZero K] {z : ι → K} {y : K}
    (hy : IsAlgebraic (Algebra.adjoin ℚ (Set.range z)) y) :
    ∃ H : MvPolynomial (Option ι) ℤ, H ≠ 0 ∧ aeval (fun o : Option ι => o.elim y z) H = 0 := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  by_contra w713276
  have w512847 : AlgebraicIndependent ℤ fun o : Option ι => o.elim y z :=
    algebraicIndependent_iff.2 fun H hH => by_contra fun h0 => w713276 ⟨H, h0, hH⟩
  exact (AlgebraicIndependent.option_iff.1 (w512847.extendScalars ℚ)).2 hy

private theorem w965116 {K ι : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) K := by
  refine ⟨fun y => ?_⟩
  obtain ⟨r, hr, s, hs, rfl⟩ :=
    IntermediateField.mem_adjoin_iff_div.1 (hx ▸ IntermediateField.mem_top (x := y))
  by_cases hs0 : s = 0
  · rw [hs0, div_zero]
    exact isAlgebraic_zero
  refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h => hs0 ?_, ?_⟩
  · have := congrArg (Polynomial.coeff · 1) h
    simpa using congrArg Subtype.val this
  · simp [mul_div_cancel₀ _ hs0]

private theorem w657225 (P : Pair) :
    ∃ T : Fin P.n → Fin (P.M + 1), AlgebraicIndependent ℚ (P.x ∘ T) ∧
      ∀ y : P.K, IsAlgebraic (Algebra.adjoin ℚ (Set.range (P.x ∘ T))) y := by
  classical
  have := w965116 P.w501751
  obtain ⟨t, w082701, hT⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range P.x)
  have : Finite t := ((Set.finite_range P.x).subset w082701).to_subtype
  have := Fintype.ofFinite t
  have hcard : Nat.card t = P.n := by
    refine le_antisymm (not_lt.1 fun h => ?_) ?_
    · let emb : Fin (P.n + 1) → t := fun i => (Finite.equivFin t).symm (Fin.castLE h i)
      have w246726 : Function.Injective emb := fun i j hij =>
        Fin.castLE_injective h ((Finite.equivFin t).symm.injective hij)
      exact w159965.w084953 P.w107538 _ (hT.1.comp emb w246726)
    · let ev : Derivation ℚ P.K P.K →ₗ[P.K] t → P.K :=
        { toFun := fun D u => D u, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective ev := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro D hD
        ext y
        exact w909998 D (fun u => congrFun hD u)
          (hT.isAlgebraic_field.isAlgebraic y)
      have := Module.Finite.of_basis P.w107538
      have := LinearMap.finrank_le_finrank_of_injective hinj
      rwa [Module.finrank_eq_card_basis P.w107538, Fintype.card_fin, Module.finrank_fintype_fun_eq_card,
        ← Nat.card_eq_fintype_card] at this
  choose idx hidx using fun u : t => w082701 u.2
  let e := (Finite.equivFinOfCardEq hcard).symm
  have w254762 : P.x ∘ (idx ∘ e) = Subtype.val ∘ e := funext fun i => hidx (e i)
  refine ⟨idx ∘ e, ?_, fun y => ?_⟩
  · rw [w254762]
    exact hT.1.comp e e.injective
  · rw [w254762, e.surjective.range_comp]
    exact hT.isAlgebraic.isAlgebraic y

private theorem w739660 (w637352 : w866641) (w855606 : w850248.w469660) {K : Type}
    [Field K] [CharZero K] {n : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) :
    ∃ b : Basis (Fin n) K (Derivation ℚ K K), ∀ i j, b j (t i) = if i = j then 1 else 0 := by
  have ht' := (w850248.v791290.w831726 t).2 ht
  obtain ⟨D, -, hD⟩ := w637352 K ⊥ n t ht'
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    simpa [w850248.v791290.w268920, hD] using congrArg (fun d => d (t i)) hw
  refine ⟨Basis.mk hli fun d _ => ?_, fun i j => by simp [hD, eq_comm]⟩
  have hd : d - ∑ l, d (t l) • D l = 0 := by
    refine w855606 K ⊥ K (Fin n) t ht' _ (fun x hx => ?_) fun i => ?_
    · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ r
    · simp [hD]
  rw [sub_eq_zero.1 hd]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private theorem w267892 (P : Pair) (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K))
    (u : Fin P.n → P.K) :
    P.w965591 u = { P with w107538 := b }.w965591 u * (b.toMatrix P.w107538).det := by
  rw [Pair.w965591, Pair.w965591, ← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  conv_lhs => rw [← b.sum_toMatrix_smul_self P.w107538 j]
  rw [w850248.v791290.w268920, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma w921950 {ι K F : Type} [Field K] [Field F] (z : v294081 K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun l ↦ z.val (w l)) P := by
  set w362677 : ι → z.A := fun l ↦ ⟨w l, hw l⟩
  have h1 : (aeval w362677 P : K) = aeval w P := comp_aeval_apply w362677 z.A.subtype.toIntAlgHom P
  have h2 : z.φ (aeval w362677 P) = aeval (fun l ↦ z.φ (w362677 l)) P :=
    comp_aeval_apply w362677 z.φ.toIntAlgHom P
  have w573381 : ∀ x : z.A, z.val x = z.φ x := fun x ↦ by simp [v294081.val]
  refine ⟨h1 ▸ (aeval w362677 P).2, ?_⟩
  rw [← h1, w573381, h2]
  exact congrArg (aeval · P) (funext fun l ↦ (w573381 (w362677 l)).symm)

private lemma v939105 {K F : Type} [Field K] [Field F] (z : v294081 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  simp only [v294081.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma v511997 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 1 = 1 := by
  simp only [v294081.val, one_mem, dite_true, ← map_one z.φ]
  rfl

private lemma v422543 {K F : Type} [Field K] [Field F] (z : v294081 K F) {x : K} (hx : x ∈ z.A)
    (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := fun h =>
  one_ne_zero (by rw [← v511997 z, ← mul_inv_cancel₀ h0, v939105 z hx hx', h, zero_mul] : (1 : F) = 0)

theorem w470167 (w637352 : w866641) (w855606 : w850248.w469660) {G : ℕ → ℕ}
    (hF : w998252 G) : w090191 := by
  classical
  intro d P B _ u hu w513829 ε hε
  obtain ⟨T, hind, halg⟩ := w657225 P
  obtain ⟨b, hb⟩ := w739660 w637352 w855606 (hind.isTranscendenceBasis_iff_isAlgebraic.2 ⟨halg⟩)
  let P' : Pair := { P with w107538 := b }
  set c := (b.toMatrix P.w107538).det with hc
  have hc0 : c ≠ 0 := by
    rw [hc, ← b.det_apply]
    exact (b.isUnit_det P.w107538).ne_zero
  have w380577 : ∀ β, P.w965591 (u β) = P'.w965591 (u β) * c :=
    fun β => w267892 P b (u β)
  have hJ' : ∀ β, P'.w965591 (u β) ≠ 0 := fun β h => w513829 β (by rw [w380577 β, h, zero_mul])
  have hquot : ∀ w : P.K, ∀ᶠ g in atTop, w913216 g P.x w := fun w => by
    obtain ⟨a, a', ha', ha⟩ := w306334 P.w501751 w
    exact ((w692499 a).and (w692499 a')).mono
      fun g h => ⟨a, a', h.1, h.2, ha', ha⟩
  have hrel : ∀ l, ∀ᶠ g in atTop, w854558 g (P.x ∘ T) (P.x l) := fun l => by
    obtain ⟨H, w152520, hH⟩ := w131308 (halg (P.x l))
    exact (w692499 H).mono fun g h => ⟨H, w152520, h, hH⟩
  have hε' : ∀ᶠ g : ℕ in atTop, 1 / (g + 1 : ℝ) ≤ ε :=
    (eventually_ge_atTop ⌈ε⁻¹⌉₊).mono fun g hg => by
      rw [one_div]
      refine inv_le_of_inv_le₀ hε ?_
      have : (⌈ε⁻¹⌉₊ : ℝ) ≤ g := by exact_mod_cast hg
      linarith [Nat.le_ceil ε⁻¹]
  obtain ⟨g, ⟨hM, w362181, w676923⟩, hB, hu', w475632⟩ : ∃ g, (P.M + P.r ≤ g ∧
      (∀ l, w854558 g (P.x ∘ T) (P.x l)) ∧ ∀ j, v992012 g (P.g j)) ∧ Fintype.card B ≤ g ∧
      (∀ β i, w913216 g P.x (u β i)) ∧ 1 / (g + 1 : ℝ) ≤ ε :=
    (((eventually_ge_atTop _).and ((eventually_all.2 hrel).and
      (eventually_all.2 fun j => w692499 (P.g j)))).and ((eventually_ge_atTop _).and
      ((eventually_all.2 fun β => eventually_all.2 fun i => hquot _).and hε'))).exists
  obtain ⟨w862875, -, w026968⟩ := hF g P' T B u ⟨hM, hind, w362181, w676923⟩ (fun i j => hb i j) hB hu' hJ'
  have hS := w998951 (Fin P.n) (G g)
  let gen : Set P.K := Set.range P.x ∪ {c, c⁻¹} ∪ Set.range (fun β => P'.w965591 (u β)) ∪
    Set.range (fun β => (P.w965591 (u β))⁻¹) ∪ Set.range (fun p : B × Fin P.n => u p.1 p.2) ∪
    Set.range (fun p : B × Fin P.n => (u p.1 p.2)⁻¹) ∪
    ((fun H => (aeval (P.x ∘ T) H)⁻¹) '' {H | v992012 (G g) H})
  have hgen : gen.Finite :=
    (((((((Set.finite_range _).union (Set.toFinite _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union (hS.image _))
  refine ⟨w862875 ∪ hgen.toFinset, fun d' hd' => ⟨G (g + d) + d, fun F _ _ w418463 z hz _ a b' => ?_⟩⟩
  obtain rfl : d' = d := hd'
  have hmem : ∀ y ∈ gen, y ∈ z.A := fun y hy => hz y (Finset.mem_union_right _ (hgen.mem_toFinset.2 hy))
  have hx : ∀ l, P.x l ∈ z.A := fun l => hmem _ (by simp [gen])
  have w970366 : c ∈ z.A := hmem _ (by simp [gen])
  have w179122 : c⁻¹ ∈ z.A := hmem _ (by simp [gen])
  have w946004 : ∀ β, P'.w965591 (u β) ∈ z.A := fun β => hmem _
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨β, rfl⟩)))))
  have w817069 : ∀ β, P.w965591 (u β) ∈ z.A := fun β => w380577 β ▸ mul_mem (w946004 β) w970366
  have w481282 : ∀ β, (P.w965591 (u β))⁻¹ ∈ z.A := fun β => hmem _
    (Or.inl (Or.inl (Or.inl (Or.inr ⟨β, rfl⟩))))
  have w598513 : ∀ β i, u β i ∈ z.A := fun β i => hmem _
    (Or.inl (Or.inl (Or.inr ⟨(β, i), rfl⟩)))
  have w457044 : ∀ β i, (u β i)⁻¹ ∈ z.A := fun β i => hmem _
    (Or.inl (Or.inr ⟨(β, i), rfl⟩))
  rcases w026968 F z fun f hf => hz f (Finset.mem_union_left _ hf) with ⟨H, w152520, w783283, hH⟩ | hineq
  · exfalso
    obtain ⟨w279836, w573381⟩ := w921950 z (P.x ∘ T) (fun i => hx (T i)) H
    have w713276 : aeval (P.x ∘ T) H ≠ 0 := fun h =>
      w152520 ((hind.restrictScalars (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero H h)
    exact v422543 z w279836 (hmem _ (Or.inr ⟨H, w783283, rfl⟩)) w713276 (w573381.trans hH)
  set γ := z.val c
  have hγ : γ ≠ 0 := v422543 z w970366 w179122 hc0
  have hj : ∀ β, γ⁻¹ * z.val (P.w965591 (u β)) = z.val (P'.w965591 (u β)) := fun β => by
    rw [w380577 β, v939105 z (w946004 β) w970366, mul_comm, mul_assoc, mul_inv_cancel₀ hγ, mul_one]
  obtain ⟨a', b'', hle⟩ := w439130.V.v665907.w838263 F B B (Fin P.n) (Fin P.n) Empty
    (fun β => z.val (P.w965591 (u β))) (fun β i => z.val (u β i))
    (fun β => z.val (P'.w965591 (u β))) (fun β i => z.val (u β i)) Empty.elim γ⁻¹ 1 (inv_ne_zero hγ)
    (fun β => v422543 z (w817069 β) (w481282 β) (w513829 β)) (fun β i => v422543 z (w598513 β i) (w457044 β i) (hu β i))
    (fun w μ hμ _ β => ⟨β, fun i' => ⟨i', rfl⟩, by
      rw [hj β, Nat.cast_one, one_mul]
      exact le_mul_of_one_le_left (w.nonneg _) hμ, fun _ => by
      rw [hj β]
      exact le_mul_of_one_le_left (w.nonneg _) hμ⟩) a b'
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.cast_one, mul_one] at hle
  have w975289 := hineq a' b''
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by
    have := NumberField.discr_ne_zero F
    exact_mod_cast Int.one_le_abs this)
  have hH : 0 ≤ logHeight fun i => z.val (P.x i) := logHeight_nonneg _
  have w093146 : 1 / (g + 1 : ℝ) * logHeight (fun i => z.val (P.x i)) ≤ ε * logHeight fun i => z.val (P.x i) :=
    mul_le_mul_of_nonneg_right w475632 hH
  subst w418463
  show _ ≤ _ + (_ + _) * _
  nlinarith [hle, w975289, w093146, hL, (Nat.cast_nonneg (finrank ℚ F) : (0 : ℝ) ≤ _)]

end w387988.w430892.w090191
