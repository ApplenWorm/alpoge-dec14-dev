import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w406939

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem v631924 {R A : Subalgebra k K} (h : R ≤ A) {y : K} (hy : IsIntegral R y) :
    IsIntegral A y := by
  obtain ⟨p, hp, hpy⟩ := hy
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, ?_⟩
  rw [eval₂_map]
  exact hpy

theorem w059386 {A B : Subalgebra k K} (hAB : A ≤ B) [Algebra.FiniteType k B]
    (hint : ∀ b ∈ B, IsIntegral A b) :
    ∃ N : Submodule A K, N.FG ∧ ∀ y, y ∈ N ↔ y ∈ B := by
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k B).FG)
  set S : Set K := Subtype.val '' (s : Set B) with hS
  have hSB : ∀ y ∈ S, y ∈ B := by
    rintro _ ⟨b, -, rfl⟩
    exact b.2
  refine ⟨(Algebra.adjoin A S).toSubmodule,
    fg_adjoin_of_finite (s.finite_toSet.image _) (fun y hy => hint y (hSB y hy)), fun y => ?_⟩
  constructor
  · intro hy
    change y ∈ Algebra.adjoin A S at hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact hSB x hx
    | algebraMap a => exact hAB a.2
    | add x y _ _ hx hy => exact B.add_mem hx hy
    | mul x y _ _ hx hy => exact B.mul_mem hx hy
  · intro hy
    have h1 : B = Algebra.adjoin k S := by
      rw [hS, ← Subalgebra.coe_val, Algebra.adjoin_image, hs, Algebra.map_top, Subalgebra.range_val]
    have h2 : Algebra.adjoin k S ≤ (Algebra.adjoin A S).restrictScalars k :=
      Algebra.adjoin_le Algebra.subset_adjoin
    rw [h1] at hy
    exact h2 hy

theorem v579723 {A B : Subalgebra k K} (W : ValuationSubring K) (hAB : A ≤ B)
    (w739831 : ∀ b ∈ B, b ∈ W) [Algebra.FiniteType k B] (hint : ∀ b ∈ B, IsIntegral A b)
    (p₁ p₂ : A) (h₁ : W.valuation (p₁ : K) < 1) (h₂ : W.valuation (p₂ : K) < 1)
    (hcov : ∀ b ∈ B, ∃ a ∈ A, ∃ β ∈ B, ∃ γ ∈ B, b = a + p₁ * β + p₂ * γ) :
    ∃ u ∈ A, W.valuation u = 1 ∧ ∀ b ∈ B, u * b ∈ A := by
  obtain ⟨N, w936655, hN⟩ := w059386 hAB hint
  set P : Submodule A K := 1
  set I : Ideal A := Ideal.span {p₁, p₂}
  have hle : N.map P.mkQ ≤ I • N.map P.mkQ := by
    rw [← Submodule.map_smul'']
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha, β, hβ, γ, hγ, rfl⟩ := hcov b ((hN b).1 hb)
    refine ⟨p₁ • β + p₂ • γ, Submodule.add_mem _
      (Submodule.smul_mem_smul (Ideal.subset_span (by simp)) ((hN β).2 hβ))
      (Submodule.smul_mem_smul (Ideal.subset_span (by simp)) ((hN γ).2 hγ)), ?_⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine Submodule.mem_one.2 ⟨⟨-a, A.neg_mem ha⟩, ?_⟩
    simp only [Algebra.smul_def]
    change -a = _
    simp
  obtain ⟨r, hr1, hr⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I _ (w936655.map _) hle
  have w537358 : ∀ c : A, W.valuation (c : K) ≤ 1 := fun c =>
    (W.valuation_le_one_iff _).2 (w739831 _ (hAB c.2))
  have hI : W.valuation ((r - 1 : A) : K) < 1 := by
    obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hr1
    rw [← hcd]
    push_cast
    refine W.valuation.map_add_lt ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (w537358 c)) h₁
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (w537358 d)) h₂
  refine ⟨r, r.2, ?_, fun b hb => ?_⟩
  · have : (r : K) = 1 + ((r - 1 : A) : K) := by push_cast; ring
    rw [this, W.valuation.map_add_eq_of_lt_left (by rwa [map_one]), map_one]
  · have := hr _ (Submodule.mem_map_of_mem ((hN b).2 hb))
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
    obtain ⟨y, hy⟩ := Submodule.mem_one.1 this
    rw [Algebra.smul_def] at hy
    change _ = (r : K) * b at hy
    rw [← hy]
    exact y.2

theorem v193183 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ} (hc : c ≠ 0)
    (h : a * c ≤ b * c) : a ≤ b := by
  exact le_of_mul_le_mul_right h (zero_lt_iff.2 hc)

theorem w154774 {P : ValuationSubring K} (hP : ∀ c : k, algebraMap k K c ∈ P) {c : k}
    (hc : c ≠ 0) : P.valuation (algebraMap k K c) = 1 := by
  have h1 := hP c
  have h2 := hP c⁻¹
  have hu : IsUnit (⟨algebraMap k K c, h1⟩ : P) :=
    IsUnit.of_mul_eq_one (⟨_, h2⟩ : P) (Subtype.ext (by
      change algebraMap k K c * algebraMap k K c⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]))
  exact (P.valuation_eq_one_iff _).1 hu

theorem w052342 {P : ValuationSubring K} {f : K} (hf : f ≠ 0) :
    f⁻¹ ∉ P ↔ P.valuation f < 1 := by
  rw [← P.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hf), inv_inv]

theorem w399731 {P : ValuationSubring K} {f : K} (h : P.valuation f = 1) : f ≠ 0 := by
  rintro rfl
  simp at h

variable [PerfectField k]

theorem v044035 (w047115 : w508443) (w430579 : w654132) (hPa : w710782) (hPl : w262670)
    (w498694 : v510282 k K) (t : K) (W : ValuationSubring K) (ht : w903725 k t)
    (hW : Over k W) (w475758 : t ∈ W) (w713667 : W ≠ ⊤) :
    ∃ x ∈ v911682 k t, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧
      ∀ b ∈ v911682 k t, u * b ∈ Algebra.adjoin k {t, x} := by
  classical
  set B := v911682 k t with w332491
  obtain ⟨⟨w776756, -, -⟩, w005232, -⟩ := w047115 k K w498694 t ht.1
  have w739831 : ∀ b ∈ B, b ∈ W := fun b hb => (w005232 W hW).2 w475758 hb
  have : Algebra.FiniteType k B := w776756.finiteType
  have : IsDedekindDomain B := w776756.w535623
  obtain ⟨w072920, w832425, w070415⟩ := w430579 K B.toSubring w776756.w535623 w776756.fraction
  have w108594 : ∀ f : K, (∀ P : ValuationSubring K, (B.toSubring : Set K) ⊆ P → f ∈ P) → f ∈ B :=
    fun f h => w072920 B.toSubring le_rfl f h
  have w541748 : (B.toSubring : Set K) ⊆ W := fun b hb => w739831 b hb
  have : IsDiscreteValuationRing W := (((hPl k K w498694).2.2.2 W hW).1 w713667).1
  obtain ⟨ϖ, w222477, w845218, w783453, hϖ⟩ : ∃ ϖ ∈ B, ϖ ≠ 0 ∧ W.valuation ϖ < 1 ∧
      ∀ f : K, W.valuation f < 1 → ∃ w : K, W.valuation w ≤ 1 ∧ f = w * ϖ := by
    obtain ⟨w837908, w452736⟩ := IsDiscreteValuationRing.exists_irreducible W
    have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer w837908).1 w452736
    obtain ⟨s, hs, w401429, w699383⟩ := (w070415 W w541748).1 (w837908 : K) w837908.2
    have hs0 : s ≠ 0 := w399731 w401429
    have w781417 : (w837908 : K) ≠ 0 := fun h => w452736.ne_zero (Subtype.ext h)
    refine ⟨s * w837908, w699383, mul_ne_zero hs0 w781417, ?_, fun f hf => ?_⟩
    · rw [map_mul, w401429, one_mul]
      exact (W.valuation_lt_one_iff w837908).1 (by rw [hmax]; exact Ideal.mem_span_singleton_self _)
    · have w784762 : f ∈ W := (W.valuation_le_one_iff f).1 hf.le
      have hm : (⟨f, w784762⟩ : W) ∈ IsLocalRing.maximalIdeal W := (W.valuation_lt_one_iff _).2 hf
      rw [hmax] at hm
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hm
      refine ⟨a * s⁻¹, ?_, ?_⟩
      · rw [map_mul, map_inv₀, w401429, inv_one, mul_one]
        exact (W.valuation_le_one_iff _).2 a.2
      · have : f = a * w837908 := (congrArg Subtype.val ha).symm
        rw [this]
        field_simp
  have w076415 : ∀ f : K, W.valuation f < 1 → W.valuation f ≤ W.valuation ϖ := by
    intro f hf
    obtain ⟨w, hw, rfl⟩ := hϖ f hf
    rw [map_mul]
    exact mul_le_of_le_one_left' hw
  set φ : B →+* W := (B.val.toRingHom).codRestrict W (fun b => w739831 b b.2)
  set Q : Ideal B := (IsLocalRing.maximalIdeal W).comap φ
  have w103713 : ∀ b : B, b ∈ Q ↔ W.valuation (b : K) < 1 := fun b => W.valuation_lt_one_iff (φ b)
  have w703124 : Q.IsMaximal := by
    refine Ring.DimensionLEOne.maximalOfPrime ?_ inferInstance
    intro h
    have : (⟨ϖ, w222477⟩ : B) ∈ Q := (w103713 _).2 w783453
    rw [h, Ideal.mem_bot] at this
    exact w845218 (congrArg Subtype.val this)
  letI : Field (B ⧸ Q) := Ideal.Quotient.field Q
  have : Algebra.FiniteType k (B ⧸ Q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Q) (Ideal.Quotient.mkₐ_surjective k Q)
  have : Module.Finite k (B ⧸ Q) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ Q)
  have : Algebra.IsSeparable k (B ⧸ Q) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have w062960 : ∀ (b : B) (p : k[X]),
      Ideal.Quotient.mk Q (aeval b p) = aeval (Ideal.Quotient.mk Q b) p :=
    fun b p => (aeval_algHom_apply (Ideal.Quotient.mkₐ k Q) b p).symm
  obtain ⟨α0, hα0⟩ := Field.exists_primitive_element k (B ⧸ Q)
  obtain ⟨α, w625108, w718240⟩ : ∃ α : B ⧸ Q, k⟮α⟯ = ⊤ ∧ α ≠ 0 := by
    by_cases h : α0 = 0
    · refine ⟨1, ?_, one_ne_zero⟩
      rw [IntermediateField.adjoin_one, ← hα0, h, IntermediateField.adjoin_zero]
    · exact ⟨α0, hα0, h⟩
  have hgen : ∀ z : B ⧸ Q, ∃ p : k[X], aeval α p = z := by
    intro z
    have : z ∈ (k⟮α⟯).toSubalgebra := by rw [w625108]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic α), Algebra.adjoin_singleton_eq_range_aeval] at this
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp⟩
  set g := minpoly k α with w799495
  have hsep : g.Separable := Algebra.IsSeparable.isSeparable k α
  have hg0 : g.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral α) w718240
  have w165561 : aeval α g = 0 := minpoly.aeval k α
  have w371273 : t ∈ B := by
    rw [w332491, v911682, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    exact isIntegral_algebraMap (R := Algebra.adjoin k {t}) (A := K)
      (x := ⟨t, Algebra.subset_adjoin rfl⟩)
  set w144969 : B := ⟨t, w371273⟩
  set w176318 := minpoly k (Ideal.Quotient.mk Q w144969)
  set w921388 : K := aeval t w176318 with w437883
  have w978368 : w921388 ∈ B := by
    rw [w437883, show t = (w144969 : K) from rfl, ← aeval_subalgebra_coe]
    exact (aeval w144969 w176318).2
  have w966556 : W.valuation w921388 < 1 := by
    have : aeval w144969 w176318 ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, w062960]
      exact minpoly.aeval k _
    rw [w103713, aeval_subalgebra_coe] at this
    exact this
  have w383602 : w921388 ≠ 0 := fun h0 =>
    ht.1 ⟨w176318, minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), h0⟩

  have w598214 : ∀ b ∈ B, W.valuation b ≤ 1 := fun b hb => (W.valuation_le_one_iff b).2 (w739831 b hb)
  have hcoe : ∀ (b : B) (p : k[X]), ((aeval b p : B) : K) = aeval (b : K) p :=
    fun b p => aeval_subalgebra_coe p B b
  obtain ⟨x0, hx0⟩ := Ideal.Quotient.mk_surjective α
  obtain ⟨x1, w586753, hx1⟩ : ∃ x1 : B, Ideal.Quotient.mk Q x1 = α ∧
      ¬ W.valuation (aeval (x1 : K) g) ≤ W.valuation ϖ ^ 2 := by
    by_contra hcon
    push_neg at hcon
    set w307723 : B := ⟨ϖ, w222477⟩
    have w129703 : w307723 ∈ Q := (w103713 _).2 w783453
    have e0 := hcon x0 hx0
    have e1 := hcon (x0 + w307723) (by rw [map_add, hx0, Ideal.Quotient.eq_zero_iff_mem.2 w129703, add_zero])
    obtain ⟨c, hc⟩ := binomExpansion (g.map (algebraMap k B)) x0 w307723
    rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap, eval_map_algebraMap] at hc
    have hc' := congrArg Subtype.val hc
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, hcoe] at hc' e1
    have key : aeval (x0 : K) (derivative g) * ϖ =
        aeval ((x0 : K) + ϖ) g - aeval (x0 : K) g - (c : K) * ϖ ^ 2 := by
      rw [hc']
      ring
    have hle : W.valuation (aeval (x0 : K) (derivative g)) * W.valuation ϖ ≤
        W.valuation ϖ * W.valuation ϖ := by
      rw [← map_mul, key, ← pow_two]
      refine W.valuation.map_sub_le (W.valuation.map_sub_le e1 e0) ?_
      rw [map_mul, map_pow]
      exact mul_le_of_le_one_left' (w598214 _ c.2)
    have w197245 : W.valuation (aeval (x0 : K) (derivative g)) < 1 :=
      lt_of_le_of_lt (v193183 (by simpa using w845218) hle) w783453
    have : Ideal.Quotient.mk Q (aeval x0 (derivative g)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 ((w103713 _).2 (by rwa [hcoe]))
    rw [w062960, hx0] at this
    exact hsep.aeval_derivative_ne_zero w165561 this

  have w635700 : ∀ P : ValuationSubring K, (B.toSubring : Set K) ⊆ P → w921388 ∈ P := fun P hP => hP w978368
  set S : Finset (ValuationSubring K) := (w832425 w921388⁻¹).toFinset with w677583
  have w092814 : ∀ P, P ∈ S ↔ (B.toSubring : Set K) ⊆ P ∧ P.valuation w921388 < 1 := by
    intro P
    rw [w677583, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, w052342 w383602]
  have w328628 : W ∈ S := (w092814 W).2 ⟨w541748, w966556⟩
  have w945551 : w921388 ^ 2 ≠ 0 := pow_ne_zero 2 w383602
  obtain ⟨x, hxS, w538510⟩ := hPa K B.toSubring w776756.w535623 w776756.fraction S
    (fun P => if P = W then (x1 : K) else 0) (w921388 ^ 2)⁻¹ (fun P hP => ((w092814 P).1 hP).1)
  have hsplit : ∀ P : ValuationSubring K, ∀ a : K,
      x - a = w921388 ^ 2 * ((w921388 ^ 2)⁻¹ * (x - a)) := fun P a => by field_simp
  have hxB : x ∈ B := w108594 x fun P hP => by
    by_cases w572634 : P ∈ S
    · have w745873 : (if P = W then (x1 : K) else 0) ∈ P := by
        split_ifs
        · exact hP x1.2
        · exact P.zero_mem
      have := add_mem w745873 (mul_mem (pow_mem (w635700 P hP) 2) (hxS P w572634))
      rwa [← hsplit P, add_sub_cancel] at this
    · exact w538510 P w572634 hP
  have hxW : W.valuation (x - x1) ≤ W.valuation ϖ ^ 2 := by
    have h1 := hxS W w328628
    rw [if_pos rfl] at h1
    rw [hsplit W, map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 h1))
      (pow_le_pow_left' (w076415 _ w966556) 2)
  have hxP : ∀ P ∈ S, P ≠ W → P.valuation x < 1 := by
    intro P w572634 w755951
    have h1 := hxS P w572634
    rw [if_neg w755951, sub_zero] at h1
    have : x = w921388 ^ 2 * ((w921388 ^ 2)⁻¹ * x) := by field_simp
    rw [this, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((P.valuation_le_one_iff _).2 h1))
      (pow_lt_one' ((w092814 P).1 w572634).2 two_ne_zero)
  set w625762 : B := ⟨x, hxB⟩
  have w092456 : W.valuation ϖ ^ 2 < 1 := pow_lt_one' w783453 two_ne_zero
  have w052096 : Ideal.Quotient.mk Q w625762 = α := by
    rw [← w586753, Ideal.Quotient.eq, w103713]
    exact lt_of_le_of_lt hxW w092456

  have w536415 : ∀ p : k[X], aeval x p ∈ B := fun p => by
    rw [show x = (w625762 : K) from rfl, ← hcoe]
    exact (aeval w625762 p).2
  obtain ⟨hx, w099048⟩ : ∃ y : K, y = aeval x g := ⟨_, rfl⟩
  have w133302 : hx ∈ B := w099048 ▸ w536415 g
  have hdiff : W.valuation (hx - aeval (x1 : K) g) ≤ W.valuation ϖ ^ 2 := by
    obtain ⟨d, hd⟩ := sub_dvd_eval_sub w625762 x1 (g.map (algebraMap k B))
    rw [eval_map_algebraMap, eval_map_algebraMap] at hd
    have hd' := congrArg Subtype.val hd
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, hcoe] at hd'
    rw [w099048, show x = (w625762 : K) from rfl, hd', map_mul]
    exact le_trans (mul_le_of_le_one_right' (w598214 _ d.2)) hxW
  have w404685 : W.valuation hx < 1 := by
    have : aeval w625762 g ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, w062960, w052096, w165561]
    rw [w103713, hcoe] at this
    rwa [w099048]
  have w932305 : ¬ W.valuation hx ≤ W.valuation ϖ ^ 2 := fun h => hx1 (by
    have e : aeval (x1 : K) g = hx - (hx - aeval (x1 : K) g) := by ring
    rw [e]
    exact W.valuation.map_sub_le h hdiff)
  have w717289 : hx ≠ 0 := fun h0 => w932305 (by rw [h0, map_zero]; exact zero_le')
  have w374981 : ∀ f : K, W.valuation f < 1 → W.valuation f ≤ W.valuation hx := by
    obtain ⟨w, hw, hwe⟩ := hϖ hx w404685
    have hw1 : W.valuation w = 1 := by
      refine le_antisymm hw (not_lt.1 fun hlt => w932305 ?_)
      obtain ⟨w', hw', w840514⟩ := hϖ w hlt
      rw [hwe, w840514, map_mul, map_mul, pow_two, mul_assoc]
      exact mul_le_of_le_one_left' hw'
    intro f hf
    rw [hwe, map_mul, hw1, one_mul]
    exact w076415 f hf
  have w652994 : ∀ P ∈ S, P ≠ W → P.valuation hx = 1 := by
    intro P w572634 w755951
    have hP := ((w092814 P).1 w572634).1
    have w248363 : ∀ c : k, algebraMap k K c ∈ P := fun c => hP (B.algebraMap_mem c)
    have e := congrArg (aeval x) (divX_mul_X_add g)
    simp only [map_add, map_mul, aeval_X, aeval_C] at e
    rw [w099048, ← e]
    refine (P.valuation.map_add_eq_of_lt_right ?_).trans (w154774 w248363 hg0)
    rw [w154774 w248363 hg0, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.valuation_le_one_iff _).2 (hP (w536415 _))))
      (hxP P w572634 w755951)

  have w337317 : ∀ q ∈ B, W.valuation q < 1 → ∃ β ∈ B, ∃ γ ∈ B, q = w921388 * β + hx * γ := by
    intro q w713750 w094685
    have w681560 : ∀ P ∈ S, q / hx ∈ P := by
      intro P hP
      rw [← P.valuation_le_one_iff, map_div₀]
      by_cases w755951 : P = W
      · subst w755951
        exact (div_le_one₀ (zero_lt_iff.2 (by simpa using w717289))).2 (w374981 q w094685)
      · rw [w652994 P hP w755951, div_one, P.valuation_le_one_iff]
        exact ((w092814 P).1 hP).1 w713750
    obtain ⟨γ, w575956, w512751⟩ := hPa K B.toSubring w776756.w535623 w776756.fraction S
      (fun _ => q / hx) w921388⁻¹ (fun P hP => ((w092814 P).1 hP).1)
    have w775557 : γ ∈ B := w108594 γ fun P hP => by
      by_cases w572634 : P ∈ S
      · have e : γ = q / hx + w921388 * (w921388⁻¹ * (γ - q / hx)) := by field_simp; ring
        rw [e]
        exact add_mem (w681560 P w572634) (mul_mem (w635700 P hP) (w575956 P w572634))
      · exact w512751 P w572634 hP
    refine ⟨(q - hx * γ) / w921388, w108594 _ fun P hP => ?_, γ, w775557, by field_simp; ring⟩
    by_cases w572634 : P ∈ S
    · have e : (q - hx * γ) / w921388 = -hx * (w921388⁻¹ * (γ - q / hx)) := by field_simp; ring
      rw [e]
      exact mul_mem (neg_mem (hP w133302)) (w575956 P w572634)
    · have hinv : w921388⁻¹ ∈ P := by
        by_contra hc
        exact w572634 ((w092814 P).2 ⟨hP, (w052342 w383602).1 hc⟩)
      rw [div_eq_mul_inv]
      exact mul_mem (sub_mem (hP w713750) (mul_mem (hP w133302) (hP w775557))) hinv
  have hsx : ({x} : Set K) ⊆ {t, x} := Set.singleton_subset_iff.2 (Set.mem_insert_of_mem t rfl)
  have hst : ({t} : Set K) ⊆ {t, x} := Set.singleton_subset_iff.2 (Set.mem_insert t {x})
  have hAB : Algebra.adjoin k {t, x} ≤ B := Algebra.adjoin_le (by
    rintro y (rfl | rfl)
    exacts [w371273, hxB])
  have hint : ∀ b ∈ B, IsIntegral (Algebra.adjoin k {t, x}) b := by
    intro b hb
    rw [w332491, v911682, Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hb
    exact v631924 (Algebra.adjoin_mono hst) hb
  have hA1 : w921388 ∈ Algebra.adjoin k {t, x} :=
    Algebra.adjoin_mono hst (aeval_mem_adjoin_singleton k t)
  have hA2 : hx ∈ Algebra.adjoin k {t, x} :=
    w099048 ▸ Algebra.adjoin_mono hsx (aeval_mem_adjoin_singleton k x)
  obtain ⟨u, w598513, hu1, w108786⟩ := v579723 W hAB w739831 hint ⟨w921388, hA1⟩ ⟨hx, hA2⟩ w966556 w404685 (by
    intro b hb
    obtain ⟨p, hp⟩ := hgen (Ideal.Quotient.mk Q ⟨b, hb⟩)
    have hq : W.valuation (b - aeval x p) < 1 := by
      have : (⟨b, hb⟩ - aeval w625762 p : B) ∈ Q := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, w062960, w052096, hp, sub_self]
      have := (w103713 _).1 this
      rw [Subalgebra.coe_sub, hcoe] at this
      exact this
    obtain ⟨β, hβ, γ, hγ, w221290⟩ := w337317 _ (B.sub_mem hb (w536415 p)) hq
    refine ⟨aeval x p, Algebra.adjoin_mono hsx (aeval_mem_adjoin_singleton k x), β, hβ, γ, hγ, ?_⟩
    change b = aeval x p + w921388 * β + hx * γ
    linear_combination w221290)
  exact ⟨x, hxB, u, w598513, hu1, w108786⟩

end w406939

theorem w406939 : w221525 := by
  intro _ _ w047115 w430579 hPa hPl k K _ _ _ _ w498694 t W ht hW w475758
  by_cases w713667 : W = ⊤
  · obtain ⟨W', hW', hinv⟩ : ∃ W' : ValuationSubring K, Over k W' ∧ t⁻¹ ∉ W' := by
      by_contra hcon
      push_neg at hcon
      exact ht.1 (IsAlgebraic.inv_iff.1 (((hPl k K w498694).2.1 t⁻¹).1 hcon))
    have w092233 : t ∈ W' := (W'.mem_or_inv_mem t).resolve_right hinv
    have w823394 : W' ≠ ⊤ := fun h => hinv (h ▸ trivial)
    obtain ⟨x, hx, u, hu, hu1, w108786⟩ :=
      w406939.v044035 w047115 w430579 hPa hPl w498694 t W' ht hW' w092233 w823394
    refine ⟨x, hx, u, hu, ?_, w108786⟩
    subst w713667
    have hu0 : u ≠ 0 := w406939.w399731 hu1
    exact (ValuationSubring.valuation_eq_one_iff ⊤ ⟨u, trivial⟩).1
      (IsUnit.of_mul_eq_one (⟨u⁻¹, trivial⟩ : (⊤ : ValuationSubring K))
        (Subtype.ext (mul_inv_cancel₀ hu0)))
  · exact w406939.v044035 w047115 w430579 hPa hPl w498694 t W ht hW w475758 w713667

end w439130.w285463
