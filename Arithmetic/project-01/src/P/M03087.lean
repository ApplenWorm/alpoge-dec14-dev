import P.M32806
import P.M99945

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace w803620.w669288
open Set MvPowerSeries Finsupp TensorProduct
variable {k F K L σ ι : Type} [Field k] [CharZero k] [Field F] [Field K] [Field L] [Algebra k F] [Algebra k K] [Algebra k L] [Fintype σ] [DecidableEq σ]
  {t : σ → F} {D : σ → Derivation k F F}

omit [Fintype σ] [DecidableEq σ] in
theorem w411932 {p : (σ →₀ ℕ) → Prop} (h0 : p 0) (hs : ∀ α i, p α → p (α + single i 1)) (α : σ →₀ ℕ) : p α := by
  induction α using Finsupp.induction₂ with
  | zero => exact h0
  | add_single a b f m n ih =>
    clear m n
    induction b with
    | zero => simpa using ih
    | succ b ib => rw [single_add, ← add_assoc]; exact hs _ _ ib

theorem v113546 (h : w387038 t D) (b : F →ₐ[k] L) (δ : Derivation k L L) (f : F) : δ (b f) = ∑ l, δ (b (t l)) * b (D l f) := by
  let _ := b.toAlgebra
  have : IsScalarTower k F L := .of_algebraMap_eq fun x => (b.commutes x).symm
  have := h.v709014
  have e : ∀ f, (δ.compAlgebraMap F - ∑ l, δ (b (t l)) • (Algebra.linearMap F L).compDer (D l)) f = δ (b f) - ∑ l, δ (b (t l)) * b (D l f) := fun f =>
    congrArg (δ (b f) - ·) ((congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := k) (A := F) (M := L)) _ _) f).trans (Finset.sum_apply _ _ _))
  rw [← sub_eq_zero, ← e]
  refine w740347.w196953.J.w836126 _ (range t) ?_ f
  rintro _ ⟨j, rfl⟩
  simp [e, h.dual, apply_ite b]

theorem w974392 (h : w387038 t D) (a : F →ₐ[k] L) (j : σ) : ∃ δ : Derivation k L L, ∀ f, δ (a f) = a (D j f) := by
  classical
  let _ := a.toAlgebra
  have : IsScalarTower k F L := .of_algebraMap_eq fun x => (a.commutes x).symm
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F L
  obtain ⟨E, e⟩ := w719281.w979282 (w398686 h.tb hs)
  have e' : ∀ l, E (.inl j) (a (t l)) = if j = l then 1 else 0 := fun l => (e (.inl j) (.inl l)).trans (by simp)
  exact ⟨E (.inl j), fun f => by simp [v113546 h a _ f, e']⟩

theorem w220534 (h : w387038 t D) {f : F} (z : ∀ j, D j f = 0) : IsAlgebraic k f := by
  classical
  by_contra n
  obtain ⟨s, m, hs⟩ := exists_isTranscendenceBasis_superset (R := k) (s := {f}) ((algebraicIndependent_singleton_iff (⟨f, rfl⟩ : ({f} : Set F))).2 n)
  obtain ⟨E, e⟩ := w719281.w979282 hs
  have := (e ⟨f, m rfl⟩ ⟨f, m rfl⟩).symm.trans (v113546 h (.id k F) (E ⟨f, m rfl⟩) f)
  simp [z] at this

theorem w578717 (h : w387038 t D) (i j : σ) (f : F) : D i (D j f) = D j (D i f) := by
  have : ⁅D i, D j⁆ = 0 := w719281.w689368 h.tb fun b => by simp [Derivation.commutator_apply, h.dual, apply_ite (D _)]
  rw [← sub_eq_zero, ← Derivation.commutator_apply, this]
  rfl

theorem w603843 (k F : Type) [Field k] [CharZero k] [Field F] [Algebra k F] (n : ℕ) : (n + 1 : F) ≠ 0 :=
  have := w684624 k F
  Nat.cast_add_one_ne_zero n

variable {τ : F →ₐ[k] MvPowerSeries σ F}
omit [CharZero k] in
theorem v130047 (h : w169058 t D τ) (f : F) : coeff 0 (τ f) = f := h.const f
theorem w106649 (h : w169058 t D τ) (l : σ) (α : σ →₀ ℕ) : ∀ f, D l (coeff α (τ f)) = coeff α (τ (D l f)) := by
  induction α using w411932 with
  | h0 => exact fun f => by rw [v130047 h, v130047 h]
  | hs α j ih =>
    intro f
    refine mul_left_cancel₀ (w603843 k F (α j)) ?_
    rw [← h.w107538, w578717 h.tow387038, ← ih, h.w107538, Derivation.leibniz]
    simp

theorem w418882 : w803620.w872537 := by
  intro k L _ _ _ _ A B σ σ' ι _ _ _ _ _ _ _ _ _ t D τ t' D' τ' a b u c n h h' H α
  induction α using w411932 generalizing n u with
  | h0 => exact fun l => by simpa only [v130047 h, v130047 h'] using H 0 (by simpa using l)
  | hs α j ih =>
    intro l
    rw [map_add, degree_single] at l
    obtain ⟨δ, e⟩ := w974392 h.tow387038 a j
    have := ih (fun i => D j (u i)) (n - 1) (fun β m => ?_) (by omega)
    · refine mul_left_cancel₀ (w603843 k L (α j)) ?_
      rw [mul_zero, Finset.mul_sum, ← this]
      exact Finset.sum_congr rfl fun i _ => by rw [h.w107538, map_mul, map_add, map_natCast, map_one, mul_assoc]
    · have z := congrArg δ (H β (by omega))
      have s : ∑ i, a (u i) * δ (b (coeff β (τ' (c i)))) = ∑ l, δ (b (t' l)) * (β l + 1) * ∑ i, a (u i) * b (coeff (β + single l 1) (τ' (c i))) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [v113546 h'.tow387038, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [w106649 h', h'.w107538, map_mul, map_add, map_natCast, map_one]
        ring
      rw [Finset.sum_eq_zero (s := Finset.univ (α := σ')) fun l _ => by rw [H _ (by rw [map_add, degree_single]; omega), mul_zero]] at s
      simp only [map_sum, map_zero, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, s, zero_add, e] at z
      simpa only [mul_comm] using z

theorem mono {M : Type} [Monoid M] (d : σ → M) (c : ∀ i j, Commute (d i) (d j)) : ∃ P : (σ →₀ ℕ) → M, P 0 = 1 ∧ ∀ α i, P (α + single i 1) = P α * d i := by
  let Φ := MonoidHom.noncommPiCoprod (fun i => powersHom M (d i)) fun i j _ x y => (c i j).pow_pow _ _
  refine ⟨fun α => Φ fun i => .ofAdd (α i), map_one Φ, fun α i => ?_⟩
  have e : d i = Φ (Pi.mulSingle i (.ofAdd 1)) := ((MonoidHom.noncommPiCoprod_mulSingle (fun i => powersHom M (d i)) i (.ofAdd 1)).trans (pow_one _)).symm
  rw [e, ← map_mul]
  refine congrArg Φ (funext fun j => ?_)
  by_cases q : j = i
  · subst q; simp
  · simp [q]

theorem w001061 (α : σ →₀ ℕ) (i : σ) : ∏ j, ((α + single i 1 : σ →₀ ℕ) j).factorial = (α i + 1) * ∏ j, (α j).factorial := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ (fun j => (α j).factorial) (Finset.mem_univ i), ← mul_assoc, ← Nat.factorial_succ]
  congr 1
  · simp
  · exact Finset.prod_congr rfl fun j m => by simp [Finset.ne_of_mem_erase m]

omit [Fintype σ] in
theorem w664255 {s s' : MvPowerSeries σ F} {i : σ} (h : ∀ α, coeff α s' = (α i + 1) * coeff (α + single i 1) s) (α : σ →₀ ℕ) : coeff α (s' * X i) = α i * coeff α s := by
  rw [X_def, coeff_mul_monomial]
  split_ifs with q
  · obtain ⟨β, rfl⟩ := exists_add_of_le q
    rw [add_tsub_cancel_left, h, add_comm β]
    simp [add_comm]
  · rw [single_le_iff, not_le, Nat.lt_one_iff] at q
    simp [q]

omit [Fintype σ] in
theorem w360058 {s s' r r' : MvPowerSeries σ F} {i : σ} (h : ∀ α, coeff α s' = (α i + 1) * coeff (α + single i 1) s)
    (h' : ∀ α, coeff α r' = (α i + 1) * coeff (α + single i 1) r) (α : σ →₀ ℕ) : coeff α (s * r' + r * s') = (α i + 1) * coeff (α + single i 1) (s * r) := by
  have e := coeff_add_mul_monomial α (single i 1) (s * r' + r * s') 1
  rw [mul_one, ← X_def, show (s * r' + r * s') * X i = s * (r' * X i) + s' * X i * r by ring, map_add, coeff_mul, coeff_mul, ← Finset.sum_add_distrib] at e
  rw [← e, coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p m => ?_
  have := congrArg (fun β : σ →₀ ℕ => (β i : F)) (Finset.HasAntidiagonal.mem_antidiagonal.1 m)
  simp only [Finsupp.add_apply, single_eq_same, Nat.cast_add, Nat.cast_one] at this
  rw [w664255 h, w664255 h', ← this]
  ring

theorem ext (h : w387038 t D) : ∃ τ, w169058 t D τ := by
  have := w684624 k F
  obtain ⟨P, p0, w603763⟩ := mono (fun i => ((D i).toLinearMap : Module.End k F)) fun i j => LinearMap.ext (w578717 h i j)
  let T : F →ₗ[k] MvPowerSeries σ F := LinearMap.pi fun α => ((∏ j, (α j).factorial : ℕ) : F)⁻¹ • P α
  have e : ∀ f α, coeff α (T f) = ((∏ j, (α j).factorial : ℕ) : F)⁻¹ * P α f := fun _ _ => rfl
  have z : ∀ f, coeff 0 (T f) = f := fun f => by simp [e, p0]
  have d : ∀ f i α, coeff α (T (D i f)) = (α i + 1) * coeff (α + single i 1) (T f) := fun f i α => by
    rw [e, e, w603763, w001061, Nat.cast_mul, mul_inv, Nat.cast_add_one, mul_assoc, mul_inv_cancel_left₀ (w603843 k F _)]
    rfl
  have m : ∀ α f g, coeff α (T (f * g)) = coeff α (T f * T g) := fun α => by
    induction α using w411932 with
    | h0 => exact fun f g => by rw [z, coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, z, z]
    | hs α i ih =>
      refine fun f g => mul_left_cancel₀ (w603843 k F (α i)) ?_
      rw [← d, ← w360058 (d f i) (d g i), Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_add, map_add, ih, ih]
  have m' : ∀ f g, T (f * g) = T f * T g := fun f g => MvPowerSeries.ext fun α => m α f g
  have o : T 1 = 1 := mul_left_cancel₀ (a := T 1) (fun n => by simpa [n] using z 1) (by rw [← m', mul_one, mul_one])
  exact ⟨AlgHom.ofLinearMap T o m', h, z, d⟩

theorem v594492 (h : w169058 t D τ) (i : σ) : τ (t i) = C (t i) + X i := MvPowerSeries.ext fun α => by
  induction α using w411932 with
  | h0 => simp [h.const]
  | hs α j _ =>
    refine mul_left_cancel₀ (w603843 k F (α j)) ?_
    rw [← h.w107538, h.dual, map_add, coeff_C, coeff_X, ite_eq_right (show ¬ α + single j 1 = 0 by simp), zero_add]
    by_cases q : j = i
    · subst q
      by_cases a : α = 0 <;> simp [coeff_one, a]
    · rw [ite_eq_right q, ite_eq_right fun e => by simpa [q] using DFunLike.congr_fun e j]
      simp

variable [Algebra F K] [IsScalarTower k F K]
theorem v456095 [Fintype ι] (g : v775441 k K) (h : w169058 t D τ) {u : ι → K} (li : LinearIndependent k u) (n : ℕ) :
    ∀ c : ι → F, (Function.support c).ncard < n → v762676 τ u c = 0 → c = 0 := by
  induction n with
  | zero => exact fun _ l => absurd l (Nat.not_lt_zero _)
  | succ n ih =>
    intro c l z
    by_contra n0
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := Function.ne_iff.1 n0
    have z' : v762676 τ u (fun x => c x / c i) = 0 := by
      simp only [v762676, div_eq_mul_inv, map_mul, ← mul_assoc, ← Finset.sum_mul]
      exact mul_eq_zero_of_left z _
    have co : ∀ (c : ι → F) α, coeff α (v762676 τ u c) = ∑ x, u x * algebraMap F K (coeff α (τ (c x))) := fun c α => by simp [v762676, coeff_C_mul]
    have d : ∀ j, (fun x => D j (c x / c i)) = 0 := fun j => ih _ (lt_of_lt_of_le (ncard_lt_ncard (t := Function.support c)
      ⟨fun x m e => m (by simp [e]), fun s => s (a := i) hi (by simp [div_self hi])⟩)
      (Nat.lt_succ_iff.1 l)) (MvPowerSeries.ext fun α => by
        have := congrArg (coeff (α + single j 1)) z'
        rw [co] at this ⊢
        simp only [h.w107538, map_mul, mul_left_comm (u _), ← Finset.mul_sum, this, map_zero, mul_zero])
    choose a ha using fun x => IntermediateField.mem_bot.1 (g _ (w220534 h.tow387038 fun j => congrFun (d j) x).algebraMap)
    have := congrArg (coeff 0) z'
    simp only [co, v130047 h, ← ha, map_zero] at this
    have a0 := Fintype.linearIndependent_iff.1 li a (by simpa only [Algebra.smul_def, mul_comm] using this) i
    simpa [a0, div_self hi] using ha i

theorem w401430 [Fintype ι] (g : v775441 k K) (h : w169058 t D τ) (u : ι → K) (c : ι → F) : v762676 τ u c = 0 ↔ ∑ i, u i ⊗ₜ[k] c i = 0 := by
  let Φ : K ⊗[k] F →+ MvPowerSeries σ K := liftAddHom ((AddMonoidHom.mul.comp (C (σ := σ) (R := K)).toAddMonoidHom).flip.comp
    ((MvPowerSeries.map (algebraMap F K)).comp τ.toRingHom).toAddMonoidHom).flip fun r x y => by
      show C (r • x) * MvPowerSeries.map (algebraMap F K) (τ y) = C x * MvPowerSeries.map (algebraMap F K) (τ (r • y))
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_mul, τ.commutes, MvPowerSeries.algebraMap_apply, map_C, ← IsScalarTower.algebraMap_apply]
      ring
  have e : ∀ (κ : Type) [Fintype κ] (u : κ → K) (c : κ → F), v762676 τ u c = Φ (∑ i, u i ⊗ₜ[k] c i) := fun κ _ u c => by rw [map_sum]; rfl
  rw [e]
  refine ⟨fun z => ?_, fun z => by rw [z, map_zero]⟩
  obtain ⟨w, hw⟩ := eq_repr_basis_left (Module.Free.chooseBasis k K) (∑ i, u i ⊗ₜ[k] c i)
  rw [← hw, Finsupp.sum, ← Finset.sum_coe_sort] at z ⊢
  rw [← e] at z
  have := v456095 g h ((Module.Free.chooseBasis k K).linearIndependent.comp _ Subtype.val_injective) _ _ (Nat.lt_succ_self _) z
  exact Finset.sum_eq_zero fun i _ => by rw [show w i = 0 from congrFun this i, tmul_zero]

end w803620.w669288
