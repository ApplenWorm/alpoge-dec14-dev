import P.M13943
set_option autoImplicit false

namespace w957154.w718456.V
open MvPolynomial Filter Topology Module

theorem w443571 {σ B : Type} [Fintype σ] [CommRing B] [Algebra ℂ B] {P : MvPolynomial σ ℂ} {e : ℕ} (h : P.IsHomogeneous e)
    (c : B) (w : σ → B) : aeval (fun i => c * w i) P = c ^ e * aeval w P := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = e := by
    rw [← h (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]; ring

theorem w583522 (r e : ℕ) : finrank ℂ (homogeneousSubmodule (Fin (r + 1)) ℂ e) = (e + r).choose r := by
  have : homogeneousSubmodule (Fin (r + 1)) ℂ e = restrictSupport ℂ ((Finset.univ : Finset (Fin (r + 1))).finsuppAntidiag e : Finset _) := by
    ext P
    rw [mem_restrictSupport_iff, mem_homogeneousSubmodule]
    refine forall_congr' fun d => ?_
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  rw [this, finrank_eq_card_basis (basisRestrictSupport ℂ _)]
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]
  rw [show r + 1 + e - 1 = e + r by omega, Nat.choose_symm_add]

theorem v054060 (r c : ℕ) : Tendsto (fun e : ℕ => ((e + c).choose r : ℝ) * r.factorial / e ^ r) atTop (𝓝 1) := by
  have h1 := ((Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop 0] with n hn; positivity)).1 (isEquivalent_choose r)).comp (tendsto_add_atTop_nat c)
  have h2 := ((tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)).const_add 1).pow r
  have := h1.mul h2
  simp only [add_zero, one_pow, mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (1 : ℝ) + c / n = (n + c) / n := by field_simp
  simp only [Function.comp, Pi.div_apply, this, div_pow, Nat.cast_add]
  field_simp

variable {Ω : Type} [Field Ω] [Algebra ℂ Ω] {r : ℕ}

theorem w489201 (u : Fin (r + 1) → Ω) (k : Fin (r + 1)) (h : u k ≠ 0) :
    IntermediateField.adjoin ℂ (w955610.v343061 u) = IntermediateField.adjoin ℂ (Set.range fun i : Fin r => u (k.succAbove i) / u k) := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin.mono _ _ _ ?_)
  · have : ∀ i, u i / u k ∈ IntermediateField.adjoin ℂ (Set.range fun i : Fin r => u (k.succAbove i) / u k) := fun i =>
      k.succAboveCases (by rw [div_self h]; exact one_mem _) (fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) i
    rintro _ ⟨i, j, rfl⟩
    have := div_mem (this i) (this j)
    rwa [div_div_div_cancel_right₀ h] at this
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, _, rfl⟩

theorem v777704 (τ : Fin r → Ω) (h : Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (Set.range τ)) = r) : AlgebraicIndependent ℂ τ := by
  have := (faithfulSMul_iff_algebraMap_injective ℂ (IntermediateField.adjoin ℂ (Set.range τ))).2 (RingHom.injective _)
  let x : Fin r → IntermediateField.adjoin ℂ (Set.range τ) := fun i => ⟨τ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have e : ∀ P : MvPolynomial (Fin r) ℂ, (aeval x P : Ω) = aeval τ P := fun P =>
    AlgHom.congr_fun (algHom_ext (f := (IntermediateField.val _).comp (aeval x)) (g := aeval τ) fun i => by simp [x]) P
  have : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (Set.range x)) (IntermediateField.adjoin ℂ (Set.range τ)) := ⟨fun a => by
    obtain ⟨s, t, ha⟩ := (IntermediateField.mem_adjoin_range_iff _ _ _).1 a.2
    exact isAlgebraic_algebraMap (⟨a, (IntermediateField.mem_adjoin_range_iff _ _ _).2
      ⟨s, t, Subtype.ext (by rw [ha, ← e, ← e]; rfl)⟩⟩ : IntermediateField.adjoin ℂ (Set.range x))⟩
  have := IntermediateField.isAlgebraic_adjoin_iff_top.1 this
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ x (by simp [h])).1.map'
    (f := IntermediateField.val _) Subtype.val_injective

theorem w545244 (u : Fin (r + 1) → Ω) (k : Fin (r + 1)) (hk : u k ≠ 0) (h : w955610.v159054 ℂ (w955610.v343061 u) = r) :
    AlgebraicIndependent ℂ (fun i : Fin r => u i.succ / u 0) ∧ u 0 ≠ 0 := by
  have a : ∀ k, u k ≠ 0 → AlgebraicIndependent ℂ fun i : Fin r => u (k.succAbove i) / u k := fun k hk =>
    v777704 _ (by rw [← w489201 u k hk]; exact h)
  have h0 : ∀ i, u i ≠ 0 := fun i => k.succAboveCases hk (fun i => (div_ne_zero_iff.1 ((a k hk).ne_zero i)).1) i
  exact ⟨a 0 (h0 0), h0 0⟩

theorem w857491 (u : Fin (r + 1) → Ω) (h0 : u 0 ≠ 0) (hτ : AlgebraicIndependent ℂ fun i : Fin r => u i.succ / u 0) (e : ℕ) :
    finrank ℂ ↥(Submodule.span ℂ (Set.range u) ^ e) = (e + r).choose r ∧
      ∀ a ∈ Submodule.span ℂ (Set.range u) ^ e, a / u 0 ^ e ∈ IntermediateField.adjoin ℂ (w955610.v343061 u) := by
  have e1 : Submodule.span ℂ (Set.range u) ^ e = (homogeneousSubmodule _ ℂ e).map (aeval u : A.v921748 _ →ₐ[ℂ] Ω).toLinearMap := by
    rw [← homogeneousSubmodule_one_pow, Submodule.map_pow, homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp]
    congr; ext i; simp
  have e2 : ∀ (B : Type) [Field B] [Algebra ℂ B] (w : Fin (r + 1) → B), w 0 ≠ 0 → ∀ P : A.v921748 _, P.IsHomogeneous e →
      aeval w P = w 0 ^ e * aeval (fun i : Fin r => w i.succ / w 0) (bind₁ (Fin.cons 1 X) P) := fun B _ _ w hw P hP => by
    rw [aeval_bind₁, ← w443571 hP]
    congr; ext i
    refine i.cases (by simp) fun i => ?_
    simp [mul_div_cancel₀ _ hw]
  rw [e1]
  refine ⟨?_, ?_⟩
  · rw [← w583522, ← LinearMap.range_domRestrict]
    refine LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun P hP => Subtype.ext ?_)
    have h1 : aeval u P.1 = 0 := hP
    rw [e2 Ω u h0 _ P.2] at h1
    have h2 := algebraicIndependent_iff.1 hτ _ ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ h0))
    have h3 : X 0 * P.1 = 0 := MvPolynomial.funext fun x => by
      by_cases hx : x 0 = 0
      · simp [hx]
      · have := e2 ℂ x hx _ P.2
        rw [h2, map_zero, mul_zero, aeval_eq_eval] at this
        simp [this]
    exact (mul_eq_zero.1 h3).resolve_left (X_ne_zero _)
  · rintro _ ⟨P, hP, rfl⟩
    rw [AlgHom.toLinearMap_apply, e2 Ω u h0 _ hP, mul_div_cancel_left₀ _ (pow_ne_zero _ h0), w489201 u 0 h0]
    exact (IntermediateField.mem_adjoin_range_iff _ _ _).2 ⟨bind₁ (Fin.cons 1 X) P, 1, by rw [map_one, div_one]; rfl⟩

theorem v456095 (K : IntermediateField ℂ Ω) {δ : ℕ} (v : Fin δ → Ω) (w573381 : LinearIndependent K v) (S : Submodule ℂ Ω) (hS : S.FG)
    (c : Ω) (hc : c ≠ 0) (h : ∀ a ∈ S, a / c ∈ K) : finrank ℂ ↥(S * Submodule.span ℂ (Set.range v)) = δ * finrank ℂ S := by
  have := Module.Finite.iff_fg.2 hS
  let Φ : (Fin δ → S) →ₗ[ℂ] Ω := ∑ j, (LinearMap.mulRight ℂ (v j)).comp (S.subtype.comp (LinearMap.proj j))
  have w322887 : ∀ a, Φ a = ∑ j, (a j : Ω) * v j := fun a => by simp [Φ]
  have e : S * Submodule.span ℂ (Set.range v) = LinearMap.range Φ := by
    refine le_antisymm ?_ ?_
    · conv_lhs => rw [← S.span_eq, Submodule.span_mul_span]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, _, ⟨j, rfl⟩, rfl⟩
      refine ⟨Pi.single j ⟨a, ha⟩, ?_⟩
      rw [w322887, Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
      simp
    · rintro _ ⟨a, rfl⟩
      rw [w322887]
      exact sum_mem fun j _ => Submodule.mul_mem_mul (a j).2 (Submodule.subset_span ⟨j, rfl⟩)
  rw [e, LinearMap.finrank_range_of_inj, finrank_pi_fintype]
  · simp
  · refine (injective_iff_map_eq_zero _).2 fun a ha => funext fun j => Subtype.ext ?_
    have := Fintype.linearIndependent_iff.1 w573381 (fun j => ⟨_, h _ (a j).2⟩) (by
      show ∑ j, (a j : Ω) / c * v j = 0
      simp only [div_mul_eq_mul_div]
      rw [← Finset.sum_div, ← w322887, ha, zero_div]) j
    exact (div_eq_zero_iff.1 (congrArg Subtype.val this)).resolve_right hc

theorem v387518 (S B B' : Submodule ℂ Ω) (hf : (S * B').FG) (β : Ω) (hβ : β ≠ 0) (h : ∀ x ∈ B, β * x ∈ B') :
    finrank ℂ ↥(S * B) ≤ finrank ℂ ↥(S * B') := by
  have := Module.Finite.iff_fg.2 hf
  rw [(Submodule.equivMapOfInjective (LinearMap.mulLeft ℂ β) (mul_right_injective₀ hβ) _).finrank_eq]
  refine Submodule.finrank_mono (Submodule.map_le_iff_le_comap.2 (Submodule.mul_le.2 fun a ha x hx => ?_))
  show β * (a * x) ∈ S * B'
  rw [mul_left_comm]
  exact Submodule.mul_mem_mul ha (h x hx)

theorem w395834 {κ : Type} {v : κ → Ω} {β : Ω} {B : Submodule ℂ Ω} (h : ∀ i, β * v i ∈ B) :
    ∀ x ∈ Submodule.span ℂ (Set.range v), β * x ∈ B := fun _ hx =>
  (Submodule.span_le (p := B.comap (LinearMap.mulLeft ℂ β))).2 (Set.range_subset_iff.2 h) hx

theorem den {κ : Type} (u : κ → Ω) (x : Ω) (hx : x ∈ IntermediateField.adjoin ℂ (w955610.v343061 u)) :
    ∃ m, ∃ β ∈ Submodule.span ℂ (Set.range u) ^ m, β ≠ 0 ∧ β * x ∈ Submodule.span ℂ (Set.range u) ^ m := by
  have c : ∀ c : ℂ, ∃ m, ∃ β ∈ Submodule.span ℂ (Set.range u) ^ m, β ≠ 0 ∧
      β * algebraMap ℂ Ω c ∈ Submodule.span ℂ (Set.range u) ^ m := fun c =>
    ⟨0, 1, Submodule.one_le.1 (pow_zero _).ge, one_ne_zero, by rw [pow_zero, one_mul]; exact Submodule.algebraMap_mem c⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, j, rfl⟩ := hx
    by_cases h : u j = 0
    · simpa [h] using c 0
    · exact ⟨1, u j, by rw [pow_one]; exact Submodule.subset_span ⟨j, rfl⟩, h,
        by rw [pow_one, mul_div_cancel₀ _ h]; exact Submodule.subset_span ⟨i, rfl⟩⟩
  | algebraMap x => exact c x
  | add x y _ _ h1 h2 =>
    obtain ⟨m, β, a1, a2, a3⟩ := h1
    obtain ⟨n, γ, w747348, w583709, w462446⟩ := h2
    refine ⟨m + n, β * γ, by rw [pow_add]; exact Submodule.mul_mem_mul a1 w747348, mul_ne_zero a2 w583709, ?_⟩
    rw [pow_add, show β * γ * (x + y) = β * x * γ + β * (γ * y) by ring]
    exact add_mem (Submodule.mul_mem_mul a3 w747348) (Submodule.mul_mem_mul a1 w462446)
  | inv x _ h1 =>
    obtain ⟨m, β, a1, a2, a3⟩ := h1
    by_cases h : x = 0
    · simpa [h] using c 0
    · exact ⟨m, β * x, a3, mul_ne_zero a2 h, by rwa [mul_inv_cancel_right₀ h]⟩
  | mul x y _ _ h1 h2 =>
    obtain ⟨m, β, a1, a2, a3⟩ := h1
    obtain ⟨n, γ, w747348, w583709, w462446⟩ := h2
    refine ⟨m + n, β * γ, by rw [pow_add]; exact Submodule.mul_mem_mul a1 w747348, mul_ne_zero a2 w583709, ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    exact Submodule.mul_mem_mul a3 w462446

theorem up {κ : Type} (u : κ → Ω) {δ : ℕ} (v : Basis (Fin δ) (IntermediateField.adjoin ℂ (w955610.v343061 u)) Ω) (b : Submodule ℂ Ω)
    (hb : b.FG) : ∃ m, ∃ β ∈ Submodule.span ℂ (Set.range u) ^ m, β ≠ 0 ∧
      ∀ x ∈ b, β * x ∈ Submodule.span ℂ (Set.range u) ^ m * Submodule.span ℂ (Set.range v) := by
  obtain ⟨n, s, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hb
  choose m β h1 h2 h3 using fun k : Fin n × Fin δ => den u _ (v.repr (s k.1) k.2).2
  have pr : ∀ T : Finset (Fin n × Fin δ), ∏ k ∈ T, β k ∈ Submodule.span ℂ (Set.range u) ^ ∑ k ∈ T, m k := fun T => by
    induction T using Finset.induction_on with
    | empty => exact Submodule.one_le.1 (pow_zero _).ge
    | insert k T hk ih => rw [Finset.prod_insert hk, Finset.sum_insert hk, pow_add]; exact Submodule.mul_mem_mul (h1 k) ih
  refine ⟨_, _, pr Finset.univ, Finset.prod_ne_zero_iff.2 fun k _ => h2 k, w395834 fun i => ?_⟩
  rw [← v.sum_repr (s i), Finset.mul_sum]
  refine sum_mem fun j _ => ?_
  rw [IntermediateField.smul_def, smul_eq_mul, ← mul_assoc, ← Finset.prod_erase_mul _ _ (Finset.mem_univ (i, j)),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ (i, j)), pow_add, mul_assoc _ (β _)]
  exact Submodule.mul_mem_mul (Submodule.mul_mem_mul (pr _) (h3 (i, j))) (Submodule.subset_span ⟨j, rfl⟩)

theorem w098420 (_ : w957154.A.w648548) (hB : w957154.A.w710439) : w957154.A.w410692 := by
  intro ι _ p r hp q hq
  have := hp.1
  obtain ⟨k, hk⟩ : ∃ k, q k ∉ p := by
    by_contra hn
    obtain ⟨m, g, N, w586492, w314287, -, h⟩ := hq
    have e : A.v657442 p q = ⊥ := Submodule.span_eq_bot.2 (by
      rintro _ ⟨k, rfl⟩; exact Ideal.Quotient.eq_zero_iff_mem.2 (not_not.1 fun h => hn ⟨k, h⟩))
    obtain ⟨n, hn, n0⟩ := (Submodule.ne_bot_iff _).1 w314287
    have := h (Submodule.mul_mem_mul (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self g)
      (Submodule.subset_span ⟨none, rfl⟩)) hn)
    rw [e, pow_succ, Submodule.mul_bot, Submodule.bot_mul] at this
    simp [A.w255389, w586492, n0] at this
  have hI : ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : ι → Ω), w955610.w001567 ℂ y = p →
      AlgebraicIndependent ℂ (fun i : Fin r => aeval y (q i.succ) / aeval y (q 0)) ∧ aeval y (q 0) ≠ 0 := fun Ω _ _ y hy =>
    w545244 (fun k => aeval y (q k)) k (fun e => hk (hy ▸ e)) (((hB ι p r hp).2 _ Ω y q hy ⟨k, hk⟩).1.1 hq)
  obtain ⟨Φ, _, _, _, _, _⟩ : ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra ℂ Φ) (_ : Algebra (A.v921748 ι ⧸ p) Φ)
      (_ : IsScalarTower ℂ (A.v921748 ι ⧸ p) Φ), IsFractionRing (A.v921748 ι ⧸ p) Φ :=
    ⟨FractionRing (A.v921748 ι ⧸ p), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  let f := IsScalarTower.toAlgHom ℂ (A.v921748 ι ⧸ p) Φ
  have hf : Function.Injective f := IsFractionRing.injective _ _
  obtain ⟨y, e⟩ : ∃ y : ι → Φ, ∀ h, aeval y h = f (Ideal.Quotient.mk p h) :=
    ⟨_, fun h => (AlgHom.congr_fun (aeval_unique (f.comp (Ideal.Quotient.mkₐ ℂ p))) h).symm⟩
  have hy : w955610.w001567 ℂ y = p := by
    ext h
    rw [w955610.w001567, RingHom.mem_ker, e, map_eq_zero_iff _ hf, Ideal.Quotient.eq_zero_iff_mem]
  have ht : IntermediateField.adjoin ℂ (Set.range y) = ⊤ := eq_top_iff.2 fun x _ => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A.v921748 ι ⧸ p) x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact (IntermediateField.mem_adjoin_range_iff _ _ _).2 ⟨a, b, by rw [e, e]; rfl⟩
  obtain ⟨hτ, h0⟩ := hI _ y hy
  let u : Fin (r + 1) → Φ := fun k => aeval y (q k)
  let K := IntermediateField.adjoin ℂ (w955610.v343061 u)
  have hK : Algebra.IsAlgebraic K Φ := by
    have := IsLocalization.isAlgebraic Φ (nonZeroDivisors (A.v921748 ι ⧸ p))
    have := (hτ.isTranscendenceBasis_of_trdeg_le_of_finite (by
      rw [← trdeg_add_eq ℂ (A.v921748 ι ⧸ p), hp.2, trdeg_eq_zero]; simp)).isAlgebraic_field
    rw [show K = _ from w489201 u 0 h0]; exact this
  have hfin : FiniteDimensional K Φ := by
    have h1 := IntermediateField.finiteDimensional_adjoin (K := K) (S := Set.range y) fun x _ => (hK.isAlgebraic x).isIntegral
    rw [IntermediateField.adjoin_eq_top_of_adjoin_eq_top ℂ ht] at h1
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have := Module.Free.of_divisionRing K Φ
  let v := Module.finBasis K Φ
  obtain ⟨β, hβ⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (A.v921748 ι ⧸ p)) v
  choose a ha using hβ
  refine ⟨finrank K Φ, ⟨finrank_pos, .span ℂ (Set.range a), Submodule.fg_span (Set.finite_range a),
    fun b hb hab => ?_⟩, fun Ω _ _ z hz => ⟨(hI Ω z hz).1, (hI Ω z hz).2, ?_⟩⟩
  · have fg : ∀ n, (Submodule.span ℂ (Set.range u) ^ n).FG := (Submodule.fg_span (Set.finite_range u)).pow
    have fr : ∀ n, finrank ℂ ↥(Submodule.span ℂ (Set.range u) ^ n * Submodule.span ℂ (Set.range v)) =
        finrank K Φ * (n + r).choose r := fun n => by
      rw [v456095 K v v.linearIndependent _ (fg n) _ (pow_ne_zero n h0) (w857491 u h0 hτ n).2, (w857491 u h0 hτ n).1]
    have tr : ∀ n, finrank ℂ ↥(A.v657442 p q ^ n * b) = finrank ℂ ↥(Submodule.span ℂ (Set.range u) ^ n * b.map f.toLinearMap) := fun n => by
      have : (A.v657442 p q).map f.toLinearMap = Submodule.span ℂ (Set.range u) := by
        rw [A.v657442, Submodule.map_span, ← Set.range_comp]
        exact congrArg _ (congrArg _ (funext fun k => (e _).symm))
      rw [(Submodule.equivMapOfInjective f.toLinearMap hf _).finrank_eq, Submodule.map_mul, Submodule.map_pow, this]
    obtain ⟨m, γ, -, w331914, hγ⟩ := up u v _ (hb.map f.toLinearMap)
    have l1 := (v054060 r r).const_mul (finrank K Φ : ℝ)
    have w079641 := (v054060 r (m + r)).const_mul (finrank K Φ : ℝ)
    rw [mul_one] at l1 w079641
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le l1 w079641 (fun n => ?_) fun n => ?_ <;>
      simp only [← mul_div_assoc, ← mul_assoc, ← Nat.cast_mul _ (Nat.choose _ _), ← add_assoc, ← fr, tr] <;> gcongr
    · refine v387518 _ _ _ ((fg n).mul (hb.map _)) (f β) ((map_ne_zero_iff _ hf).2 (nonZeroDivisors.coe_ne_zero β)) (w395834 fun i => ?_)
      exact ⟨a i, hab (Submodule.subset_span ⟨i, rfl⟩), (ha i).trans (Algebra.smul_def _ _)⟩
    · rw [pow_add, mul_assoc]
      exact v387518 _ _ _ ((fg n).mul ((fg m).mul (Submodule.fg_span (Set.finite_range v)))) γ w331914 hγ
  · have hj : Function.Injective (Ideal.Quotient.liftₐ p (aeval z : A.v921748 ι →ₐ[ℂ] Ω) fun h hh => (hz ▸ hh : h ∈ w955610.w001567 ℂ z)) :=
      (injective_iff_map_eq_zero _).2 fun x hx => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact Ideal.Quotient.eq_zero_iff_mem.2 (hz ▸ hx)
    let j : Φ →ₐ[ℂ] Ω := IsFractionRing.liftAlgHom hj
    have w626790 : ∀ h, j (aeval y h) = aeval z h := fun h => by
      rw [e]; exact IsFractionRing.lift_algebraMap (K := Φ) hj _
    rw [← IntermediateField.relfinrank_top_right, ← ht, ← IntermediateField.relfinrank_map_map _ _ j,
      IntermediateField.adjoin_map, IntermediateField.adjoin_map, ← Set.range_comp]
    congr
    · ext x
      exact ⟨fun ⟨i, k, h⟩ => ⟨_, ⟨i, k, rfl⟩, by rw [h, map_div₀, w626790, w626790]⟩,
        fun ⟨_, ⟨i, k, rfl⟩, h⟩ => ⟨i, k, by rw [← h, map_div₀, w626790, w626790]⟩⟩
    · ext i; simpa using (w626790 (X i)).symm

end w957154.w718456.V
