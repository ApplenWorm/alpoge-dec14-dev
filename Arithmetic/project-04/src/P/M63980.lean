module
public import P.M25607
public import P.M28865
public import P.M70363
public import P.M99738
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import P.M58426
public import P.M16006

@[expose] public section

noncomputable section

namespace w439130.v587466

open MvPolynomial

section Local

variable {K : Type} [Field K] [CharZero K]

private theorem w513540 {κ : Type} [Fintype κ] [DecidableEq κ] (D : Subalgebra ℚ K)
    (M : Matrix κ κ K) (h : ∀ a b, M a b ∈ D) : M.det ∈ D := by
  let M' : Matrix κ κ D := Matrix.of fun a b => ⟨M a b, h a b⟩
  have hM : M = (D.val : D →+* K).mapMatrix M' := by
    ext a b
    rfl
  rw [hM, ← RingHom.map_det]
  exact (M'.det).2

private theorem w192630 {κ : Type} (s : Finset κ) (D : κ → Derivation ℚ K K) (a : K) :
    (∑ k ∈ s, D k) a = ∑ k ∈ s, D k a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Derivation.add_apply, ih]

omit [CharZero K] in
private theorem w706321 {κ : Type} [Fintype κ] [DecidableEq κ]
    (N : Matrix κ κ K) (k : κ) (w : κ → K) :
    ∑ j, N.adjugate j k * w j = (N.updateRow k w).det := by
  rw [← Matrix.det_transpose, ← Matrix.updateCol_transpose, ← Matrix.cramer_apply,
    Matrix.cramer_eq_adjugate_mulVec, ← Matrix.adjugate_transpose]
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]

private theorem w169947 {A κ : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    [Fintype κ] [DecidableEq κ] (φ : A →ₐ[ℚ] K) (hφ : Function.Injective φ) {v : A} (w573381 : v ≠ 0)
    (x : κ → A) (d : κ → Derivation ℚ K K)
    (hdx : ∀ a j, d a (φ (x j)) = if a = j then 1 else 0)
    (hd : ∀ a h, ∃ b, φ v * d a (φ h) = φ b)
    (w592256 : Algebra.trdeg ℚ A ≤ Fintype.card κ) :
    (aeval fun j => algebraMap A (Localization.Away v) (x j) :
      MvPolynomial κ ℚ →ₐ[ℚ] Localization.Away v).toRingHom.Etale := by
  classical
  have : IsDomain A := hφ.isDomain φ.toRingHom
  have w103759 : φ v ≠ 0 := fun h0 => w573381 (hφ (by rw [h0, map_zero]))
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℚ A).FG)
  let s : Set K := insert (φ v)⁻¹ (φ '' (t : Set A))
  let D := Algebra.adjoin ℚ s
  have w715598 : (φ v)⁻¹ ∈ D := Algebra.subset_adjoin (Set.mem_insert _ _)
  have w208071 : ∀ a, φ a ∈ D := by
    intro a
    have ha : a ∈ Algebra.adjoin ℚ (t : Set A) := by rw [ht]; trivial
    have w428092 : φ a ∈ (Algebra.adjoin ℚ (t : Set A)).map φ := ⟨a, ha, rfl⟩
    rw [AlgHom.map_adjoin] at w428092
    exact Algebra.adjoin_mono (Set.subset_insert _ _) w428092
  have w811978 : ∀ a h, d a (φ h) ∈ D := by
    intro a h
    obtain ⟨b, hb⟩ := hd a h
    have : d a (φ h) = (φ v)⁻¹ * φ b := by rw [← hb]; field_simp
    rw [this]
    exact D.mul_mem w715598 (w208071 b)
  let ψ : A →ₐ[ℚ] D := φ.codRestrict D w208071
  have hψ : ∀ a, (ψ a : K) = φ a := fun a => rfl
  have w536362 : IsUnit (ψ v) :=
    isUnit_iff_exists_inv.mpr ⟨⟨(φ v)⁻¹, w715598⟩, Subtype.ext (by simp [hψ, w103759])⟩
  have hunit : ∀ m : Submonoid.powers v, IsUnit (ψ m) := by
    rintro ⟨m, n, rfl⟩
    simpa [map_pow] using w536362.pow n
  let L : Localization.Away v →ₐ[ℚ] D :=
    IsLocalization.liftAlgHom (M := Submonoid.powers v) (f := ψ) hunit
  have w348655 : Function.Injective (algebraMap A (Localization.Away v)) :=
    IsLocalization.injective (Localization.Away v) (powers_le_nonZeroDivisors_of_noZeroDivisors w573381)
  have w041251 : Function.Injective L := by
    have := (IsLocalization.lift_injective_iff (M := Submonoid.powers v)
      (S := Localization.Away v) (g := ψ.toRingHom) hunit).mpr fun a b =>
        ⟨fun h => congrArg ψ (w348655 h), fun h => congrArg _ (hφ (congrArg Subtype.val h))⟩
    exact this
  have w646179 : Function.Surjective L := by
    rintro ⟨z, hz⟩
    obtain ⟨a, n, ha⟩ : ∃ a n, z * φ v ^ n = φ a := by
      induction hz using Algebra.adjoin_induction with
      | mem z hz =>
        rcases hz with rfl | ⟨b, -, rfl⟩
        · exact ⟨1, 1, by rw [pow_one, inv_mul_cancel₀ w103759, map_one]⟩
        · exact ⟨b, 0, by simp⟩
      | algebraMap q => exact ⟨algebraMap ℚ A q, 0, by simp⟩
      | add z w _ _ hz hw =>
        obtain ⟨a, n, ha⟩ := hz
        obtain ⟨b, m, hb⟩ := hw
        exact ⟨a * v ^ m + b * v ^ n, n + m, by
          rw [map_add, map_mul, map_mul, map_pow, map_pow, ← ha, ← hb]; ring⟩
      | mul z w _ _ hz hw =>
        obtain ⟨a, n, ha⟩ := hz
        obtain ⟨b, m, hb⟩ := hw
        exact ⟨a * b, n + m, by rw [map_mul, ← ha, ← hb]; ring⟩
    refine ⟨IsLocalization.mk' (Localization.Away v) a (⟨v ^ n, n, rfl⟩ : Submonoid.powers v), ?_⟩
    rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_mk'_spec]
    apply Subtype.ext
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_mul, hψ, map_pow,
      SubmonoidClass.coe_pow]
    rw [← ha]
    ring
  let e : Localization.Away v ≃ₐ[ℚ] D := AlgEquiv.ofBijective L ⟨w041251, w646179⟩
  have : IsDomain (Localization.Away v) := w041251.isDomain (L : Localization.Away v →+* D)
  let x' : κ → D := fun j => ⟨φ (x j), w208071 _⟩
  have hM : (Matrix.of fun a j => d a (x' j : K)) = 1 := by
    ext a j
    simp [x', hdx, Matrix.one_apply]
  have hfin : s.Finite := (t.finite_toSet.image _).insert _
  have w553300 := w729997.w702235 s hfin x' d 1 D.one_mem
    (by rw [hM, Matrix.det_one, one_mul]) (by
      intro z hz i
      rw [hM]
      apply w513540
      intro a b
      rw [Matrix.updateCol_apply]
      split_ifs
      · rcases hz with rfl | ⟨b', -, rfl⟩
        · rw [Derivation.leibniz_inv, smul_eq_mul]
          exact D.mul_mem (D.neg_mem (D.pow_mem w715598 2)) (w811978 a v)
        · exact w811978 a b'
      · rw [Matrix.one_apply]
        split_ifs
        · exact D.one_mem
        · exact D.zero_mem) (by
      have : FaithfulSMul ℚ A :=
        (faithfulSMul_iff_algebraMap_injective ℚ A).mpr (algebraMap ℚ A).injective
      have : FaithfulSMul A (Localization.Away v) :=
        (faithfulSMul_iff_algebraMap_injective A _).mpr w348655
      have := IsLocalization.isAlgebraic (Localization.Away v) (Submonoid.powers v)
      have h2 := trdeg_add_eq (A := Localization.Away v) ℚ A
      have h3 : Algebra.trdeg A (Localization.Away v) = 0 := trdeg_eq_zero
      rw [h3, add_zero] at h2
      rw [← e.trdeg_eq, ← h2]
      exact w592256)
  have hcomp : (aeval fun j => algebraMap A (Localization.Away v) (x j) :
      MvPolynomial κ ℚ →ₐ[ℚ] Localization.Away v) = (e.symm : D →ₐ[ℚ] _).comp (aeval x') := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [aeval_X, AlgHom.comp_apply]
    show _ = e.symm (x' j)
    rw [eq_comm, AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    change φ (x j) = ((IsLocalization.lift (M := Submonoid.powers v) (g := ψ.toRingHom) hunit
      (algebraMap A (Localization.Away v) (x j)) : D) : K)
    rw [IsLocalization.lift_eq]
    rfl
  rw [hcomp]
  exact RingHom.Etale.stableUnderComposition _ _ w553300 (RingHom.Etale.of_bijective e.symm.bijective)

end Local

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem w126505.w728849 [Algebra ℚ B] [CharZero K] [Algebra.FiniteType ℚ B] [FaithfulSMul B K]
    [Finite ι] {y : ι → K} (hy : ∀ a, y a ≠ 0) (P : w126505 B ν g y) (c : ι) {σ Φ : Type} [Fintype σ]
    [DecidableEq σ] (f : Φ → σ → B) (W : Φ → B) (hW : Ideal.span (Set.range W) = ⊤)
    (E : Φ → σ → Derivation ℚ K K)
    (w754727 : ∀ l i j, E l i (algebraMap B K (f l j)) = if i = j then algebraMap B K (W l) else 0)
    (w374189 : ∀ l i b, E l i (algebraMap B K b) ∈ (algebraMap B K).range)
    (w131366 : ∀ l i a, E l i (y a / y c) ∈ w667821 B y c)
    (w371273 : Algebra.trdeg ℚ B ≤ Fintype.card σ) (htc : Algebra.trdeg B (w667821 B y c) ≤ g) :
    Algebra.Smooth B (w667821 B y c) ∧ P.v577474 c := by
  classical
  have hBK : Function.Injective (algebraMap B K) := FaithfulSMul.algebraMap_injective B K
  have : IsDomain B := hBK.isDomain _
  have : Algebra.FiniteType ℚ (w667821 B y c) :=
    Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have hBC : Function.Injective (algebraMap B (w667821 B y c)) := fun a b h =>
    hBK (by simpa using congrArg Subtype.val h)
  have w355375 : ∀ l i {h : K}, h ∈ w667821 B y c → E l i h ∈ w667821 B y c := by
    intro l i h hh
    change h ∈ Algebra.adjoin B _ at hh
    induction hh using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      exact w131366 l i a
    | algebraMap b =>
      obtain ⟨b', hb'⟩ := w374189 l i b
      rw [← hb']
      exact Subalgebra.algebraMap_mem _ b'
    | add z w _ _ hz hw =>
      rw [map_add]
      exact add_mem hz hw
    | mul z w hz' hw' hz hw =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem hz' hw) (mul_mem hw' hz)
  have hR : ∀ l : {l // W l ≠ 0}, (aeval fun i => algebraMap B (Localization.Away (W l.1)) (f l.1 i) :
      MvPolynomial σ ℚ →ₐ[ℚ] Localization.Away (W l.1)).toRingHom.Etale := by
    rintro ⟨l, hl⟩
    have w880090 : algebraMap B K (W l) ≠ 0 := by rwa [ne_eq, map_eq_zero_iff _ hBK]
    refine w169947 (IsScalarTower.toAlgHom ℚ B K) hBK hl (f l)
      (fun i => (algebraMap B K (W l))⁻¹ • E l i) ?_ ?_ w371273
    · intro i j
      simp only [Derivation.smul_apply, IsScalarTower.coe_toAlgHom', w754727, smul_eq_mul]
      split_ifs <;> simp [w880090]
    · intro i h
      obtain ⟨b, hb⟩ := w374189 l i h
      refine ⟨b, ?_⟩
      simp only [Derivation.smul_apply, IsScalarTower.coe_toAlgHom', smul_eq_mul]
      rw [hb]
      field_simp
  have w731062 : Ideal.span (Set.range fun l : {l // W l ≠ 0} => W l.1) = ⊤ := by
    rw [eq_top_iff, ← hW, Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    by_cases hl : W l = 0
    · rw [hl]
      exact (Ideal.span _).zero_mem
    · exact Ideal.subset_span ⟨⟨l, hl⟩, rfl⟩
  have w038255 : (1 : B) ∈ (Ideal.span (Set.range fun l : {l // W l ≠ 0} => W l.1)).radical := by
    rw [w731062]
    exact Ideal.le_radical Submodule.mem_top
  have w763924 : Algebra.trdeg ℚ (w667821 B y c) ≤ Fintype.card (σ ⊕ Fin g) := by
    have : FaithfulSMul ℚ B :=
      (faithfulSMul_iff_algebraMap_injective ℚ B).mpr (algebraMap ℚ B).injective
    have : FaithfulSMul B (w667821 B y c) := (faithfulSMul_iff_algebraMap_injective B _).mpr hBC
    rw [← trdeg_add_eq (A := w667821 B y c) ℚ B, Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
    exact add_le_add w371273 htc
  have key : ∀ I : Fin g → ι, P.v882934 c I ≠ 0 →
      (aeval fun k => algebraMap (w667821 B y c)
        (Localization.Away (⟨P.v882934 c I, P.w882981 hy c I⟩ : w667821 B y c))
        ⟨y (I k) / y c, w834210 y (I k) c⟩ :
        MvPolynomial (Fin g) B →ₐ[B] _).toRingHom.Etale := by
    intro I w513829
    let J := P.v882934 c I
    let u : w667821 B y c := ⟨J, P.w882981 hy c I⟩
    let w804753 : Fin g → w667821 B y c := fun k => ⟨y (I k) / y c, w834210 y (I k) c⟩
    let N : Matrix (Fin g) (Fin g) K := Matrix.of fun i j => P.deriv j (y (I i) / y c)
    have w368594 : J = P.volume * N.det := rfl
    let Δ : Fin g → K → K := fun k h => P.volume * (N.updateRow k fun j => P.deriv j h).det
    have hΔ : ∀ k {h : K}, h ∈ w667821 B y c → Δ k h ∈ w667821 B y c := by
      intro k h hh
      have := P.w894766 hy (f := Function.update (fun i => y (I i) / y c) k h)
        (fun i => by
          rcases eq_or_ne i k with rfl | hik
          · simpa using hh
          · simpa [Function.update_of_ne hik] using w834210 y (I i) c)
      convert this using 3
      ext i j
      rcases eq_or_ne i k with rfl | hik
      · simp [Matrix.updateRow_self]
      · simp [Matrix.updateRow_ne hik, Function.update_of_ne hik, N]
    let δ : Fin g → Derivation ℚ K K := fun k =>
      J⁻¹ • ∑ j, (P.volume * N.adjugate j k) • (P.deriv j).restrictScalars ℚ
    have hδ : ∀ k h, δ k h = J⁻¹ * Δ k h := by
      intro k h
      simp only [δ, Δ]
      simp
      left
      rw [← w706321, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have w887109 : ∀ k b, δ k (algebraMap B K b) = 0 := by
      intro k b
      simp [δ]
    have w223827 : ∀ k k', δ k (y (I k') / y c) = if k = k' then 1 else 0 := by
      intro k k'
      rw [hδ]
      have w908846 : (fun j => P.deriv j (y (I k') / y c)) = N k' := rfl
      simp only [Δ, w908846]
      split_ifs with w058584
      · subst w058584
        rw [Matrix.updateRow_eq_self, ← w368594]
        exact inv_mul_cancel₀ w513829
      · rw [Matrix.det_zero_of_row_eq w058584 (by
          rw [Matrix.updateRow_self, Matrix.updateRow_ne (Ne.symm w058584)])]
        simp
    have hC : ∀ l : {l // W l ≠ 0}, (aeval fun i => algebraMap (w667821 B y c)
        (Localization.Away (algebraMap B (w667821 B y c) (W l.1) * u))
        (Sum.elim (fun i => algebraMap B (w667821 B y c) (f l.1 i)) w804753 i) :
        MvPolynomial (σ ⊕ Fin g) ℚ →ₐ[ℚ] _).toRingHom.Etale := by
      rintro ⟨l, hl⟩
      have w880090 : algebraMap B K (W l) ≠ 0 := by rwa [ne_eq, map_eq_zero_iff _ hBK]
      let E' : σ → Derivation ℚ K K := fun i =>
        (algebraMap B K (W l))⁻¹ • (E l i - ∑ k, E l i (y (I k) / y c) • δ k)
      have hφ : ∀ z : w667821 B y c, IsScalarTower.toAlgHom ℚ (w667821 B y c) K z = z := fun z => rfl
      have w573381 : algebraMap B (w667821 B y c) (W l) * u ≠ 0 := by
        intro h0
        have := congrArg Subtype.val h0
        simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Subalgebra.coe_zero] at this
        exact mul_ne_zero w880090 w513829 this
      refine w169947 (IsScalarTower.toAlgHom ℚ (w667821 B y c) K) Subtype.val_injective w573381
        (Sum.elim (fun i => algebraMap B (w667821 B y c) (f l i)) w804753) (Sum.elim E' δ) ?_ ?_ w763924
      · intro a j
        rcases a with i | k <;> rcases j with j | k'
        · simp only [Sum.elim_inl, hφ, Subalgebra.coe_algebraMap, E', Derivation.smul_apply,
            Derivation.sub_apply, w754727, w192630, Derivation.smul_apply,
            w887109, smul_eq_mul, mul_zero, Finset.sum_const_zero, sub_zero, Sum.inl.injEq]
          split_ifs <;> simp [w880090]
        · simp only [Sum.elim_inl, Sum.elim_inr, hφ, E', w804753, Derivation.smul_apply,
            Derivation.sub_apply, w192630, Derivation.smul_apply,
            w223827, smul_eq_mul, mul_ite, mul_one, mul_zero, reduceCtorEq, ite_false]
          simp [Finset.sum_ite_eq']
        · simp [hφ, w887109]
        · simp [hφ, w804753, w223827]
      · intro a h
        rcases a with i | k
        · refine ⟨u * ⟨E l i h, w355375 l i h.2⟩ - ∑ k, ⟨E l i (y (I k) / y c),
            w355375 l i (w834210 y (I k) c)⟩ * ⟨Δ k h, hΔ k h.2⟩, ?_⟩
          have hs : ∑ k, E l i (y (I k) / y c) * (J⁻¹ * Δ k h) =
              J⁻¹ * ∑ k, E l i (y (I k) / y c) * Δ k h := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
          simp only [Sum.elim_inl, hφ, E', Derivation.smul_apply, Derivation.sub_apply,
            w192630, Derivation.smul_apply, smul_eq_mul, hδ,
            Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_algebraMap,
            AddSubmonoidClass.coe_finsetSum, hs, u]
          generalize ∑ k, E l i (y (I k) / y c) * Δ k h = S
          field_simp
          rw [mul_sub, mul_div_cancel₀ _ w513829]
        · refine ⟨algebraMap B (w667821 B y c) (W l) * ⟨Δ k h, hΔ k h.2⟩, ?_⟩
          simp only [Sum.elim_inr, hφ, hδ, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, u]
          field_simp
          exact mul_div_cancel_left₀ _ w513829
    have hfr := w729997.w332965 (A := ℚ) (1 : B)
      (fun l : {l // W l ≠ 0} => W l.1) w038255 (fun l => f l.1) u w804753 hR hC
    rw [map_one, one_mul] at hfr
    exact hfr
  let U : {I : Fin g → ι // P.v882934 c I ≠ 0} → w667821 B y c := fun I =>
    ⟨P.v882934 c I.1, P.w882981 hy c I.1⟩
  have hU : Ideal.span (Set.range U) = ⊤ := by
    rw [eq_top_iff, ← P.w379516 hy c, Ideal.span_le]
    rintro _ ⟨I, rfl⟩
    by_cases hI : P.v882934 c I = 0
    · have h0 : (⟨P.v882934 c I, P.w882981 hy c I⟩ : w667821 B y c) = 0 := Subtype.ext hI
      simp only [h0]
      exact (Ideal.span _).zero_mem
    · exact Ideal.subset_span ⟨⟨I, hI⟩, rfl⟩
  have w387345 : ∀ I, Algebra.Smooth B (Localization.Away (U I)) := fun I =>
    w729997.w657367 _ (key I.1 I.2)
  have hsmooth : Algebra.Smooth B (w667821 B y c) := by
    have w808078 := w729997.w289776 (A := B) U 1
      (by rw [hU]; exact Ideal.le_radical Submodule.mem_top) w387345
    have e : w667821 B y c ≃ₐ[w667821 B y c] Localization.Away (1 : w667821 B y c) :=
      IsLocalization.atUnits (w667821 B y c) (Submonoid.powers 1) (by simp)
    exact Algebra.Smooth.of_equiv (e.restrictScalars B).symm
  refine ⟨hsmooth, ?_⟩
  intro m a b hab
  obtain ⟨⟨I, hI⟩⟩ : Nonempty {I : Fin g → ι // P.v882934 c I ≠ 0} := by
    by_contra w713276
    rw [not_nonempty_iff] at w713276
    rw [Set.range_eq_empty U, Ideal.span_empty] at hU
    exact bot_ne_top hU
  have hN : (Matrix.of fun i j => P.deriv j (y (I i) / y c)).det ≠ 0 := right_ne_zero_of_mul hI
  refine w729997.w664481 (H := K) Subtype.val_injective
    (fun k => (⟨y (I k) / y c, w834210 y (I k) c⟩ : w667821 B y c))
    ⟨P.v882934 c I, P.w882981 hy c I⟩ (fun h => hI (congrArg Subtype.val h)) (key I hI)
    (fun j => (P.deriv j).compAlgebraMap (w667821 B y c)) ?_ _ ?_
  · have hT : (Matrix.of fun a j => (P.deriv a).compAlgebraMap (w667821 B y c)
        (⟨y (I j) / y c, w834210 y (I j) c⟩ : w667821 B y c)) =
        (Matrix.of fun i j => P.deriv j (y (I i) / y c)).transpose := by
      ext
      rfl
    rw [hT, Matrix.det_transpose]
    exact hN
  · intro j
    simpa [map_sum, Algebra.smul_def] using hab j

end w439130.v587466
