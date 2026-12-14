module
public import P.M22139

@[expose] public section

namespace w439130.V.w052580

open Module Polynomial

variable {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K]

private theorem w262692 (δ : Derivation ℚ K K) (c : k) :
    δ (algebraMap k K c) = 0 := by
  have hsep : (minpoly ℚ c).Separable := Algebra.IsSeparable.isSeparable ℚ c
  have h0 : aeval (algebraMap k K c) (minpoly ℚ c) = 0 := by
    rw [Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have h1 := congrArg δ h0
  rw [Derivation.map_aeval, map_zero] at h1
  have h2 : aeval (algebraMap k K c) (derivative (minpoly ℚ c)) ≠ 0 := by
    rw [Polynomial.aeval_algebraMap_apply]
    exact (_root_.map_ne_zero _).2 (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ c))
  exact (smul_eq_zero.1 h1).resolve_left h2

private noncomputable def w028596 (δ : Derivation ℚ K K) : Derivation k K K :=
  Derivation.mk'
    { toFun := δ
      map_add' := δ.map_add
      map_smul' := fun c x => by
        simp [Algebra.smul_def, w262692] }
    fun a b => δ.leibniz a b

private noncomputable def w974881 (δ : Derivation ℚ K K) : Ω[K⁄k] →ₗ[K] K :=
  (w028596 δ).liftKaehlerDifferential

private theorem w403180 (δ : Derivation ℚ K K) (v : K) :
    w974881 (k := k) δ (KaehlerDifferential.D k K v) = δ v := by
  simp [w974881, w028596]

private theorem w108721 {n : ℕ} (w107538 : Basis (Fin n) K (Derivation ℚ K K))
    (φ : Ω[K⁄k] →ₗ[K] K) :
    φ = ∑ j, w107538.repr ((φ.compDer (KaehlerDifferential.D k K)).restrictScalars ℚ) j •
      w974881 (w107538 j) := by
  apply Derivation.liftKaehlerDifferential_unique
  ext v
  have h := congrArg (fun d : Derivation ℚ K K => Derivation.coeFnAddMonoidHom d v)
    (w107538.sum_repr ((φ.compDer (KaehlerDifferential.D k K)).restrictScalars ℚ))
  simp only [map_sum, Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, Derivation.coe_smul,
    Pi.smul_apply, smul_eq_mul] at h
  simp only [Derivation.coe_comp, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
    Derivation.coeFn_coe, Function.comp_apply, LinearMap.coe_sum, LinearMap.coe_smul,
    Finset.sum_apply, Pi.smul_apply, w403180, smul_eq_mul]
  rw [h]
  rfl

private theorem w546548 {n : ℕ}
    (w107538 : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Injective (LinearMap.pi fun j => w974881 (k := k) (w107538 j)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro ω hω
  rw [LinearMap.mem_ker] at hω
  refine (Module.forall_dual_apply_eq_zero_iff K ω).1 fun φ => ?_
  have hj : ∀ j, w974881 (w107538 j) ω = 0 := fun j => by simpa using congrFun hω j
  rw [w108721 w107538 φ]
  simp [hj]

private noncomputable def w240739 {n : ℕ} (w107538 : Basis (Fin n) K (Derivation ℚ K K)) :
    Ω[K⁄k] [⋀^Fin n]→ₗ[K] K :=
  (Matrix.detRowAlternating : (Fin n → K) [⋀^Fin n]→ₗ[K] K).compLinearMap
    (LinearMap.pi fun j => w974881 (w107538 j))

private theorem w857000 {n : ℕ} (w107538 : Basis (Fin n) K (Derivation ℚ K K))
    (ω : Fin n → Ω[K⁄k]) :
    w240739 w107538 ω = (Matrix.of fun i j => w974881 (w107538 j) (ω i)).det :=
  rfl

theorem w052696 : w179014 := by
  intro k K _ _ _ _ _ n hn w107538
  refine ⟨exteriorPower.alternatingMapLinearEquiv (w240739 w107538), ?_, ?_⟩
  · intro v
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, w857000]
    congr 1
    ext i j
    simp [w403180]
  · have hfin : FiniteDimensional K Ω[K⁄k] := Module.finite_of_rank_eq_nat hn
    have hrank : finrank K Ω[K⁄k] = n := Module.finrank_eq_of_rank_eq hn
    have hsurj : Function.Surjective
        (LinearMap.pi fun j => w974881 (k := k) (w107538 j)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [hrank, Module.finrank_fin_fun])).1 (w546548 w107538)
    choose e he using fun i : Fin n => hsurj (Pi.single i 1)
    set E := exteriorPower.alternatingMapLinearEquiv (w240739 (k := k) w107538)
    have hE : E (exteriorPower.ιMulti K n e) = 1 := by
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, w857000]
      have hm : (Matrix.of fun i j => w974881 (w107538 j) (e i)) = 1 := by
        ext i j
        have := congrFun (he i) j
        simp only [LinearMap.pi_apply] at this
        simp [this, Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [hm, Matrix.det_one]
    have hw : exteriorPower.ιMulti K n e ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hE
      exact zero_ne_one hE
    have w706694 : finrank K (⋀[K]^n Ω[K⁄k]) = 1 := by
      rw [exteriorPower.finrank_eq, hrank, Nat.choose_self]
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hw).1 w706694 x
    rw [map_smul, hE, smul_eq_mul, mul_one] at hx
    rw [hx, zero_smul]

end w439130.V.w052580
