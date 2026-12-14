import P.M32806

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w803620.w451569
open IntermediateField GT w955610 w740347.w196953.J Submodule Set MvPowerSeries
variable {k K σ σ' ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype ι]
  {z : σ → K} {D : σ → Derivation k K K} {z' : σ' → K} {D' : σ' → Derivation k K K} {m : ℕ} {g : K}

theorem w602523 : g ∈ w392597 D m ↔ ∀ O, w927134 k O → w588642 D O m g 1 := w106561
theorem w917347 (D : σ → Derivation k K K) (e : σ' ≃ σ) (u : σ → K) : w707046 (D ∘ e) (u ∘ e) = w707046 D u :=
  Matrix.det_submatrix_equiv_self e (Matrix.of fun a b => D a (u b))
theorem w400288 (D : σ → Derivation k K K) (e : σ' ≃ σ) {O : ValuationSubring K} {γ : O.ValueGroup} :
    w588642 (D ∘ e) O m g γ ↔ w588642 D O m g γ :=
  ⟨fun ⟨u, p, q⟩ => ⟨u ∘ e.symm, fun _ => p _, by
      have : (u ∘ e.symm) ∘ e = u := funext fun i => congrArg u (e.symm_apply_apply i)
      rwa [← w917347 D e, this]⟩,
    fun ⟨u, p, q⟩ => ⟨u ∘ e, fun _ => p _, by rwa [w917347]⟩⟩
theorem w252179 (h : w387038 z D) (e : σ' ≃ σ) : w387038 (z ∘ e) (D ∘ e) :=
  ⟨h.fg, h.tb.comp_equiv e, fun a b => (h.dual (e a) (e b)).trans (by simp)⟩
theorem w580538 {α β : Type} {x : α → K} {y : β → K} (a : IsTranscendenceBasis k x) (b : IsTranscendenceBasis k y) :
    Nonempty (α ≃ β) := Cardinal.eq.1 (a.cardinalMk_eq_trdeg.trans b.cardinalMk_eq_trdeg.symm)
theorem w443746 {S T : IntermediateField k K} (h : S ≤ T) (a : Algebra.IsAlgebraic S K) : Algebra.IsAlgebraic T K := by
  let := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower S T K := .of_algebraMap_eq' rfl
  exact Algebra.IsAlgebraic.tower_top (K := S) T
theorem w977549 {x : ι → K} : w161820 D m (fun O => (ht x O)⁻¹) g ↔ g ∈ w392597 D m ∧ ∀ i, x i * g ∈ w392597 D m := by
  simp only [w602523]
  refine ⟨fun h => ⟨fun O o => (h O o).mono (inv_le_one_of_one_le₀ (w017923 _ _)), fun i O o => (h O o).smul
    ((mul_inv_le_iff₀ (w414510 _ _)).2 (by rw [one_mul]; exact w647261 x O i))⟩, fun h O o => ?_⟩
  obtain ⟨β, hβ, w277002, e⟩ := w549013 x O
  have a : w588642 D O m (β * g) 1 := by
    rcases hβ with rfl | ⟨i, rfl⟩
    · rw [one_mul]; exact h.1 O o
    · exact h.2 i O o
  have := a.smul (g' := β⁻¹) (γ' := (ht x O)⁻¹) (by rw [map_inv₀, e, mul_one])
  rwa [inv_mul_cancel_left₀ w277002] at this
theorem w516983 {F : Type} [Field F] [Algebra k F] [Algebra F K] (τ : F →ₐ[k] MvPowerSeries σ F) {U : Set K} (u : ι → K)
    (c : ι → F) (h : range u ⊆ U) : v762676 τ u c ∈ w380327 τ U :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, (range_comp_subset_range _ _).trans h,
    ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))).symm⟩
theorem w302275 (τ : K →ₐ[k] MvPowerSeries σ K) (y : σ → K) (h : ∀ i, τ (y i) = C (y i) + X i) (g : K) :
    v762676 τ (fun p : σ → Bool => ∏ i, cond (p i) g (-(y i * g))) (fun p => ∏ i, cond (p i) (y i) 1) =
      monomial (∑ i, Finsupp.single i 1) (∏ _i : σ, g) := by
  have e : ∀ i, ∑ t : Bool, C (cond t g (-(y i * g))) * MvPowerSeries.map (algebraMap K K) (τ (cond t (y i) 1)) =
      monomial (Finsupp.single i 1) g := fun i => by
    have : (monomial (Finsupp.single i 1) g : MvPowerSeries σ K) = C g * X i := by
      rw [X_def, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]
    rw [this, Fintype.sum_bool, Bool.cond_true, Bool.cond_true, Bool.cond_false, Bool.cond_false, h, _root_.map_one, _root_.map_one,
      _root_.map_add, map_C, map_X, _root_.map_neg, _root_.map_mul]
    change C g * (C (y i) + X i) + _ = _
    ring
  rw [← prod_monomial, ← Finset.prod_congr rfl fun i _ => e i, Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [v762676, _root_.map_prod, Finset.prod_mul_distrib]
variable [CharZero k]
theorem w683317 (w676138 : w803620.w846000) (h : w387038 z D) (h' : w387038 z' D') :
    ∃ c ≠ 0, ∀ (O : ValuationSubring K) m g γ, w588642 D O m g γ ↔ w588642 D' O m (c ^ m * g) γ := by
  obtain ⟨e⟩ := w580538 h.tb h'.tb
  obtain ⟨c, c0, hc⟩ : ∃ c ≠ 0, ∀ u, w707046 (D' ∘ e) u = c * w707046 D u :=
    have := (w676138 k K h.fg σ z h.tb).2 _ _ (w252179 h' e)
    ⟨_, this.1, this.2 D h⟩
  refine ⟨c, c0, fun O m g γ => ?_⟩
  rw [← w400288 D' e]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  rw [hc u, _root_.map_mul, _root_.map_mul, _root_.map_pow, mul_pow, mul_left_comm]
  exact (mul_le_mul_iff_right₀ (pow_pos (O.valuation.pos_iff.2 c0) m)).symm
theorem w751893 (w676138 : w803620.w846000) (f : w387038 z D) : v080436 k K m ↔
    ∃ y : σ → K, IsTranscendenceBasis k y ∧ ∃ g ≠ 0, g ∈ w392597 D m ∧ ∀ i, y i * g ∈ w392597 D m := by
  constructor
  · rintro ⟨σ', _, _, z', D', f', g, w586492, h⟩
    obtain ⟨c, c0, hc⟩ := w683317 w676138 f' f
    obtain ⟨e⟩ := w580538 f.tb f'.tb
    have := w977549.1 (show w161820 D m (fun O => (ht z' O)⁻¹) (c ^ m * g) from fun O o => (hc O m g _).1 (h O o))
    exact ⟨z' ∘ e, f'.tb.comp_equiv e, c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) w586492, this.1, fun i => this.2 _⟩
  · rintro ⟨y, tb, g, w586492, h⟩
    obtain ⟨D', f', -⟩ := (w676138 k K f.fg σ y tb).1
    obtain ⟨c, c0, hc⟩ := w683317 w676138 f f'
    exact ⟨σ, _, _, y, D', f', c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) w586492, fun O o => (hc O m g _).1 (w977549.2 h O o)⟩

theorem w761743 (w676138 : w803620.w846000) (fin : w803620.w383877) (w641148 : w803620.w710439) (w786356 : w803620.w785269) : w803620.w942037 := by
  intro k K _ _ _ _ fg σ _ _ z D f m
  refine ⟨?_, fun m' => mul_le.2 fun a ha b hb => w602523.2 fun O o => ?_, fun σ' _ _ z' D' f' => ?_, ⟨fun h => ?_, fun ⟨h, al⟩ => ?_⟩,
    fun h => ⟨fun j w271445 => ?_, ?_⟩, fun gt => ?_⟩
  · obtain ⟨δ, d0, c, n, μ, h⟩ := fin k K fg σ z D f σ z
    have w : (span k {(δ ^ (m + 0 + 1))⁻¹} * (span k (insert 1 (range z)) ^ (c * (m + 0 + 1)) * v657442 k μ)).FG :=
      (fg_span_singleton _).mul (((fg_span ((finite_range z).insert 1)).pow _).mul (w346913 μ))
    have := (fg_iff_finiteDimensional _).1 w
    refine (fg_iff_finiteDimensional _).2 (finiteDimensional_of_le (S₂ := span k {(δ ^ (m + 0 + 1))⁻¹} *
      (span k (insert 1 (range z)) ^ (c * (m + 0 + 1)) * v657442 k μ)) fun g hg => ?_)
    have := Submodule.mul_mem_mul (mem_span_singleton_self (R := k) (δ ^ (m + 0 + 1))⁻¹)
      (h m 0 g fun O o => (w602523.1 hg O o).mono (pow_zero _).ge)
    rwa [inv_mul_cancel_left₀ (pow_ne_zero _ d0)] at this
  · exact ((w602523.1 ha O o).mul (w602523.1 hb O o)).mono (mul_one _).le
  · obtain ⟨c, c0, hc⟩ := w683317 w676138 f f'
    exact ⟨c, c0, fun m g => by simp only [w602523, hc]⟩
  · obtain ⟨y, tb, g, w586492, h1, h2⟩ := (w751893 w676138 f).1 h
    refine ⟨(Submodule.ne_bot_iff _).2 ⟨g, h1, w586492⟩, w443746 (adjoin.mono k _ _ ?_) tb.isAlgebraic_field⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨_, h2 i, g, h1, (mul_div_cancel_right₀ _ w586492).symm⟩
  · obtain ⟨g, h1, w586492⟩ := (Submodule.ne_bot_iff _).1 h
    have q : ∀ a ∈ w392597 D m, a / g ∈ adjoin k {a | a * g ∈ w392597 D m} := fun a ha =>
      subset_adjoin k _ (show a / g * g ∈ w392597 D m by rwa [div_mul_cancel₀ _ w586492])
    have a2 : Algebra.IsAlgebraic (adjoin k {a | a * g ∈ w392597 D m}) K := w443746 (adjoin_le_iff.2 (by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [← div_div_div_cancel_right₀ w586492]
      exact div_mem (q a ha) (q b hb))) al
    have := isAlgebraic_adjoin_iff_top.1 a2
    obtain ⟨t, t1, t2⟩ := exists_isTranscendenceBasis_subset (R := k) {a | a * g ∈ w392597 D m}
    obtain ⟨e⟩ := w580538 f.tb t2
    exact (w751893 w676138 f).2 ⟨_, t2.comp_equiv e, g, w586492, h1, fun i => t1 (e i).2⟩
  · obtain ⟨σ', _, _, z', D', f', g, w586492, h⟩ := h
    exact ⟨σ', _, _, z', D', f', g ^ j, pow_ne_zero _ w586492, fun O o => ((h O o).pow j).mono
      (pow_le_of_le_one zero_le (inv_le_one_of_one_le₀ (w017923 _ _)) w271445.ne')⟩
  · obtain ⟨y, tb, g, w586492, h1, h2⟩ := (w751893 w676138 f).1 h
    obtain ⟨D', f', -⟩ := (w676138 k K f.fg σ y tb).1
    obtain ⟨⟨τ, T⟩, hτ⟩ := w786356.1 k K fg σ y D' f'
    refine ⟨σ, inferInstance, inferInstance, y, D', τ, fun _ => 1, ∑ i, Finsupp.single i 1, T, fun i => ⟨one_pos, ?_⟩,
      monomial (∑ i, Finsupp.single i 1) (∏ _i : σ, g), ?_, ?_, fun γ' n1 w570428 => (w570428 (coeff_monomial_ne n1 _)).elim⟩
    · simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
    · rw [← w302275 τ y (hτ τ T) g]
      refine w516983 τ _ _ ?_
      rintro _ ⟨p, rfl⟩
      refine w602523.2 fun O o => ?_
      have := w611169 (D := D) (O := O) Finset.univ (m := fun _ : σ => m) (g := fun i => cond (p i) g (-(y i * g)))
        (γ := fun _ => 1) fun i _ => by
          cases p i
          · exact w602523.1 (neg_mem (h2 i)) O o
          · exact w602523.1 h1 O o
      rwa [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.prod_const_one] at this
    · rw [coeff_monomial_same]
      exact Finset.prod_ne_zero_iff.2 fun _ _ => w586492
  · obtain ⟨S, hS⟩ := f.fg
    obtain ⟨m, m0, g, w586492, h⟩ := (w641148 k K fg σ z D f S Subtype.val).1 gt
    obtain ⟨h1, h2⟩ := w977549.1 h
    refine ⟨m, m0, (Submodule.ne_bot_iff _).2 ⟨g, h1, w586492⟩, top_le_iff.1 (hS.ge.trans (adjoin.mono k _ _ fun a ha => ?_))⟩
    exact ⟨_, h2 ⟨a, ha⟩, g, h1, (mul_div_cancel_right₀ _ w586492).symm⟩

end w803620.w451569
