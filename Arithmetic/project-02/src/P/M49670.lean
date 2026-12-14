import P.M75919

noncomputable section
namespace w439130.w893729.w052580
open Module NumberField exteriorPower

namespace w888757

theorem v365672 {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {n : ℕ}
    (f : M [⋀^Fin n]→ₗ[R] N) (ξ : Fin n → M) (A : Matrix (Fin n) (Fin n) R) :
    (f fun i => Fintype.linearCombination R ξ (A i)) = A.det • f ξ := by
  have : f.compLinearMap (Fintype.linearCombination R ξ) = Matrix.detRowAlternating.smulRight (f ξ) := by
    refine (Pi.basisFun R (Fin n)).ext_alternating fun i h => ?_
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    refine (AlternatingMap.map_perm _ (Pi.basisFun R (Fin n)) σ).trans
      ((congrArg _ ?_).trans (AlternatingMap.map_perm _ (Pi.basisFun R (Fin n)) σ).symm)
    have : Matrix.detRowAlternating (Pi.basisFun R (Fin n)) = 1 :=
      (congrArg Matrix.det (Matrix.ext fun a b => by simp [Matrix.one_apply, Pi.single_apply, eq_comm])).trans
        Matrix.det_one
    simp [this]
  exact DFunLike.congr_fun this A

theorem w897939 {E M : Type} [Field E] (O : ValuationSubring E) {n : ℕ} (β : Matrix (Fin n) (Fin n) E)
    (κ : M → Fin n → E) (h : Submodule.span O (.range fun i => β i) = Submodule.span O (.range κ)) :
    Submodule.span O {β.det} = Submodule.span O (.range fun x : Fin n → M => (Matrix.of fun i => κ (x i)).det) := by
  refine le_antisymm (Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_)) (Submodule.span_le.2 ?_)
  · choose r o y hy using fun i => Submodule.mem_span_set'.1 (h.le (Submodule.subset_span ⟨i, rfl⟩))
    choose z hz using fun i l => (y i l).2
    have e : β.det = Matrix.detRowAlternating.toMultilinearMap fun i => ∑ l, (o i l : E) • κ (z i l) :=
      congrArg Matrix.det (funext fun i => by simp only [hz]; exact (hy i).symm)
    rw [e, MultilinearMap.map_sum]
    refine sum_mem fun f _ => ?_
    rw [MultilinearMap.map_smul_univ]
    exact Submodule.smul_mem _ (⟨_, prod_mem fun i (_ : i ∈ Finset.univ) => (o i (f i)).2⟩ : O)
      (Submodule.subset_span (Set.mem_range_self (f := fun x : Fin n → M => (Matrix.of fun i => κ (x i)).det)
        fun i => z i (f i)))
  · rintro _ ⟨x, rfl⟩
    choose A hA using fun i => (Submodule.mem_span_range_iff_exists_fun O).1 (h.ge (Submodule.subset_span ⟨x i, rfl⟩))
    refine Submodule.mem_span_singleton.2 ⟨(Matrix.of A).det, ?_⟩
    change O.subtype _ * _ = _
    rw [RingHom.map_det, ← Matrix.det_mul]
    exact congrArg Matrix.det (Matrix.ext fun i j => by
      rw [Matrix.of_apply, ← hA, Finset.sum_apply, Matrix.mul_apply]; rfl)

end w888757

theorem w888757 : w763101 := by
  intro hB hI E M _ _ _ _ _ _ n ξ hn hξ
  obtain ⟨c, c0, κ, hκ⟩ : ∃ c : 𝓞 E, c ≠ 0 ∧ ∃ κ : M →ₗ[𝓞 E] Fin n → 𝓞 E,
      ∀ x, Fintype.linearCombination (𝓞 E) ξ (κ x) = c • x := by
    have inj := hξ.fintypeLinearCombination_injective
    have tor : Module.IsTorsion (𝓞 E) (M ⧸ LinearMap.range (Fintype.linearCombination (𝓞 E) ξ)) := by
      rw [← finrank_eq_zero_iff_isTorsion, Submodule.finrank_quotient, hn, LinearMap.finrank_range_of_inj inj]
      simp
    obtain ⟨c, c1, c2⟩ := Submodule.annihilator_top_inter_nonZeroDivisors tor
    refine ⟨c, nonZeroDivisors.ne_zero c2, (LinearEquiv.ofInjective _ inj).symm ∘ₗ (LinearMap.lsmul _ M c).codRestrict _
      fun x => (Submodule.Quotient.mk_eq_zero _).1 (Submodule.mem_annihilator.1 c1 (Submodule.Quotient.mk x) trivial),
      fun x => by simp⟩
  have w456038 : ∀ i, κ (ξ i) = Pi.single i c := fun i => hξ.fintypeLinearCombination_injective (by simp [hκ])
  have w475049 : Function.Injective κ := fun x y e => smul_right_injective M c0 ((hκ x).symm.trans (e ▸ hκ y))
  have w879939 : (c : E) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 c0
  have hX : LinearIndependent E fun j : Fin n => (RatFunc.X : RatFunc E) ^ (j : ℕ) := by
    simpa [Function.comp_def] using (((Polynomial.basisMonomials E).linearIndependent.comp _ Fin.val_injective).map'
      (IsScalarTower.toAlgHom E (Polynomial E) (RatFunc E)).toLinearMap
        (LinearMap.ker_eq_bot.2 (IsFractionRing.injective _ _)))
  obtain ⟨K, _, _, s, hX⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra E K) (s : Fin n → K), LinearIndependent E s :=
    ⟨_, _, _, _, hX⟩
  let κ' : M →ₗ[𝓞 E] Fin n → E := (Algebra.linearMap (𝓞 E) E).compLeft _ ∘ₗ κ
  let ψ := (Fintype.linearCombination E s).restrictScalars (𝓞 E) ∘ₗ κ'
  have w997924 : Function.Injective ψ := hX.fintypeLinearCombination_injective.comp
    ((IsFractionRing.injective (𝓞 E) E).comp_left.comp w475049)
  have w693812 : ∀ i, ψ (ξ i) = (c : E) • s i := fun i => by
    simp [ψ, κ', w456038, Fintype.linearCombination_apply, Pi.single_apply, apply_ite (algebraMap (𝓞 E) E)]
  let w965044 := alternatingMapLinearEquiv (Matrix.detRowAlternating.compLinearMap κ)
  let Δ := Algebra.linearMap (𝓞 E) E ∘ₗ w965044
  have w528165 : ∀ x, Δ (ιMulti _ n x) = (Matrix.of fun i => κ' (x i)).det := fun x =>
    (congrArg (algebraMap (𝓞 E) E) (alternatingMapLinearEquiv_apply_ιMulti _ x)).trans
      (RingHom.map_det _ (Matrix.of fun i => κ (x i)))
  have w637033 : Δ (ιMulti _ n ξ) = (c : E) ^ n := by
    rw [w528165, show (Matrix.of fun i => κ' (ξ i)) = (c : E) • (1 : Matrix _ _ E) from Matrix.ext fun i j => by
      simp [κ', w456038, Pi.single_apply, Matrix.one_apply, eq_comm, apply_ite (algebraMap (𝓞 E) E)], Matrix.det_smul,
      Matrix.det_one, mul_one, Fintype.card_fin]
  have w054529 : Function.Injective Δ := by
    have := Module.finitePresentation_of_finite (𝓞 E) M
    have : Module.Projective (𝓞 E) M := Module.Flat.projective_of_finitePresentation
    obtain ⟨r, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective (𝓞 E) M
    have : IsTorsionFree (𝓞 E) (⋀[𝓞 E]^n M) := (map_injective (n := n) f hfg).moduleIsTorsionFree _ (map_smul _)
    have h : LinearMap.lsmul _ _ (c ^ n) = w965044.smulRight (ιMulti _ n ξ) := linearMap_ext (AlternatingMap.ext fun x => by
      have : ιMulti _ n (fun i => Fintype.linearCombination (𝓞 E) ξ (κ (x i))) = _ :=
        w888757.v365672 (ιMulti _ n) ξ (Matrix.of fun i => κ (x i))
      simp only [hκ, AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin] at this
      exact this.trans (congrArg (· • ιMulti _ n ξ)
        (alternatingMapLinearEquiv_apply_ιMulti (Matrix.detRowAlternating.compLinearMap κ) x).symm))
    refine (IsFractionRing.injective (𝓞 E) E).comp fun x y e => smul_right_injective _ (pow_ne_zero n c0) ?_
    exact (LinearMap.congr_fun h x).trans ((congrArg (· • ιMulti _ n ξ) e).trans (LinearMap.congr_fun h y).symm)
  have w674330 := w421296.w803717 (LinearEquiv.ofInjective ψ w997924).symm fun j => ⟨_, ξ j, rfl⟩
  have w399631 := w421296.w803717 (LinearEquiv.ofInjective Δ w054529).symm fun _ : Fin 1 => ⟨_, ιMulti _ n ξ, rfl⟩
  have e : ∀ {V W : Type} [AddCommGroup V] [Module (𝓞 E) V] [AddCommGroup W] [Module (𝓞 E) W] (f : V →ₗ[𝓞 E] W) h x,
    (LinearEquiv.ofInjective f h).symm ⟨_, x, rfl⟩ = x := fun f h => (LinearEquiv.ofInjective f h).symm_apply_apply
  simp only [e, Set.range_const] at w674330 w399631
  rw [w559686, ← w674330, ← w399631]
  simp only [w693812, w637033]
  obtain ⟨a0, β, a1, -, a2⟩ := hI E _ (LinearMap.range ψ) n (fun j => (c : E) • s j) (Submodule.fg_range _)
    (hX.units_smul fun _ => Units.mk0 _ w879939) (fun j => ⟨_, w693812 j⟩) (by
      rintro _ ⟨x, rfl⟩
      exact (Submodule.mem_span_range_iff_exists_fun E).2 ⟨fun j => κ' x j / c, by
        simp only [smul_smul, div_mul_cancel₀ _ w879939]; rfl⟩)
  obtain ⟨w277002, γ, w747348, -, w583709⟩ := hI E E (LinearMap.range Δ) 1 (fun _ => (c : E) ^ n) (Submodule.fg_range _)
    (linearIndependent_unique_iff.2 (pow_ne_zero n w879939)) (fun _ => ⟨_, w637033⟩) fun x _ =>
      (Submodule.mem_span_range_iff_exists_fun E).2 ⟨fun _ => x / c ^ n, by simp [w879939]⟩
  refine Nat.cast_injective (R := ℝ) (Real.log_injOn_pos (Set.mem_Ioi.2 (Nat.cast_pos.2 w277002.bot_lt))
    (Set.mem_Ioi.2 (Nat.cast_pos.2 a0.bot_lt)) ?_)
  rw [← a2, ← w583709]
  refine finsum_congr fun v => congrArg Real.log ?_
  have h1 := w888757.w897939 (v142819 v) ((c : E) • β v) κ' (Submodule.map_injective_of_injective
    (f := (Fintype.linearCombination E s).restrictScalars (v142819 v)) hX.fintypeLinearCombination_injective (by
      rw [Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
      refine Eq.trans (congrArg (fun f => Submodule.span (v142819 v) (.range f)) (funext fun i => ?_)) (a1 v).2
      simp only [smul_smul, mul_comm _ (c : E)]
      exact Fintype.linearCombination_apply E s _))
  have h2 : Submodule.span (v142819 v) {(γ v).det * c ^ n} = Submodule.span (v142819 v) {(β v).det * c ^ n} := by
    rw [Matrix.det_smul, Fintype.card_fin, mul_comm] at h1
    rw [h1]
    refine Eq.trans (by simp [Set.range_unique]) ((w747348 v).2.trans (le_antisymm (Submodule.span_le.2 ?_)
      (Submodule.span_mono (Set.range_subset_iff.2 fun x => ⟨_, w528165 x⟩))))
    rintro _ ⟨w, rfl⟩
    have hw : w ∈ Submodule.span (𝓞 E) (.range (ιMulti (𝓞 E) n)) := by rw [ιMulti_span]; trivial
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨x, rfl⟩ := hx; exact Submodule.subset_span ⟨x, (w528165 x).symm⟩
    | zero => simp
    | add x y _ _ hx hy => exact map_add Δ x y ▸ add_mem hx hy
    | smul a x _ hx =>
      exact map_smul Δ a x ▸ Submodule.smul_mem _ (⟨a, v.maximalIdeal.valuation_le_one a⟩ : v142819 v) hx
  have h3 : ∀ x y : E, Submodule.span (v142819 v) {x * c ^ n} ≤ Submodule.span (v142819 v) {y * c ^ n} → v x ≤ v y :=
    fun x y h => by
      obtain ⟨o, ho⟩ := Submodule.mem_span_singleton.1 (h (Submodule.mem_span_singleton_self _))
      rw [← mul_right_cancel₀ (pow_ne_zero n w879939) ((mul_assoc (o : E) y _).trans ho), map_mul]
      exact mul_le_of_le_one_left (apply_nonneg _ _) (((hB E).1 v o).1 o.2)
  exact le_antisymm (h3 _ _ h2.le) (h3 _ _ h2.ge)

end w439130.w893729.w052580
