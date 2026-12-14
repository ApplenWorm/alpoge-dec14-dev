import P.M49963
import P.M76739

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace w066933

variable {K W σ κ : Type} [Field K] [AddCommGroup W] [Module K W]

theorem w050306 (e : Basis σ K W) (l : W →ₗ[K] K) (w : W) :
    aeval (fun i => l (e i)) (v957874 e w) = l w := by
  have h :
      (aeval (fun i => l (e i)) : MvPolynomial σ K →ₐ[K] K).toLinearMap ∘ₗ v957874 e = l :=
    e.ext fun i => by simp [v957874]
  exact LinearMap.congr_fun h w

theorem w277717 (e : Basis σ K W) (f : Basis κ K W) (w : W) :
    bind₁ (fun k => v957874 e (f k)) (v957874 f w) = v957874 e w := by
  have h : (bind₁ (fun k => v957874 e (f k)) :
      MvPolynomial κ K →ₐ[K] MvPolynomial σ K).toLinearMap ∘ₗ v957874 f = v957874 e :=
    f.ext fun k => by simp [v957874]
  exact LinearMap.congr_fun h w

theorem w680141 (e : Basis σ K W) (f : Basis κ K W) {φ : MvPolynomial σ K} (h : φ ≠ 0) :
    bind₁ (fun i => v957874 f (e i)) φ ≠ 0 := by
  intro h0
  apply h
  have h1 := congrArg (bind₁ (fun k => v957874 e (f k))) h0
  rw [bind₁_bind₁, map_zero] at h1
  simp only [w277717] at h1
  simpa [v957874, bind₁_X_left] using h1

theorem v855644 {A : Type} [CommRing A] [Algebra K A] (V : ValuationSubring K) (ev : A →ₐ[K] K)
    (T : Set A) (γ : V.ValueGroup) (hT : ∀ a ∈ T, V.valuation (ev a) ≤ γ) :
    ∀ m : ℕ, ∀ a ∈ T ^ m, V.valuation (ev a) ≤ γ ^ m
  | 0, a, ha => by
    rw [pow_zero, Set.mem_one] at ha
    simp [ha]
  | m + 1, a, ha => by
    rw [pow_succ] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Set.mem_mul.mp ha
    rw [map_mul, map_mul, pow_succ]
    exact mul_le_mul' (v855644 V ev T γ hT m b hb) (hT c hc)

end w066933

theorem w066933 : w926248 := by
  intro L Ω K _ _ _ _ _ t x hL hx W _ _ _ G
  have := hx.closed
  have := hL.w861047
  let f := Module.finBasis K W
  let S : Finset K := insert 1 (G.biUnion fun g => Finset.univ.image (f.repr g))
  have hS : w534867 S := ⟨1, Finset.mem_insert_self _ _, one_ne_zero⟩
  refine ⟨v510590 K S, fun σ _ e m D φ hφ hsym => ?_⟩
  have hinj : Function.Injective (w220534 Ω : L → K) := fun a b h =>
    (algebraMap L Ω).injective ((algebraMap Ω K).injective h)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin (finrank K W) → L,
      aeval (fun k => (w220534 Ω (ℓ k) : K)) (bind₁ (fun i => v957874 f (e i)) φ) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply w066933.w680141 e f hφ
    refine MvPolynomial.funext_set (fun _ => Set.range (w220534 Ω : L → K))
      (fun _ => Set.infinite_range_of_injective hinj) fun y hy => ?_
    choose ℓ hℓ using fun k => hy k (Set.mem_univ k)
    have hy' : y = fun k => w220534 Ω (ℓ k) := funext fun k => (hℓ k).symm
    rw [hy', ← coe_aeval_eq_eval, map_zero]
    exact hc ℓ
  let l : W →ₗ[K] K := ∑ k, (w220534 Ω (ℓ k) : K) • f.coord k
  have hl : ∀ w, l w = ∑ k, (w220534 Ω (ℓ k) : K) * f.repr w k := fun w => by
    simp only [l, LinearMap.sum_apply, LinearMap.smul_apply, Basis.coord_apply,
      smul_eq_mul]
  have w524954 : (fun k => l (f k)) = fun k => (w220534 Ω (ℓ k) : K) := funext fun k => by
    simp [hl, Finsupp.single_apply]
  have w000881 : aeval (fun i => l (e i)) φ ≠ 0 := by
    rw [← w524954, aeval_bind₁] at hℓ
    simpa only [w066933.w050306] using hℓ
  refine w508209.mpr ⟨_, w000881, fun V hV => ?_⟩
  have hg : ∀ a ∈ v957874 e '' (G : Set W),
      V.valuation (aeval (fun i => l (e i)) a) ≤ v115716 (v510590 K S) V := by
    rintro _ ⟨g, hg, rfl⟩
    rw [w066933.w050306, hl]
    refine Valuation.map_sum_le _ fun k _ => ?_
    rw [map_mul]
    have h1 : V.valuation (w220534 Ω (ℓ k) : K) ≤ 1 := (V.valuation_le_one_iff _).mpr (hV (ℓ k))
    have h2 : V.valuation (f.repr g k) ≤ v115716 (v510590 K S) V := by
      have := w356637 (K := K) hS V (s := f.repr g k)
        (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨g, hg, by simp⟩))
      simpa using this
    simpa using mul_le_mul' h1 h2
  have h3 :=
    v501117 (aeval (fun i => l (e i)) : MvPolynomial σ K →ₐ[K] K).toLinearMap (hsym V hV)
  have h4 := v522662 (γ' := v115716 (v510590 K S) V ^ m) (fun s hs => by
    obtain ⟨a, ha, rfl⟩ := hs
    exact w066933.v855644 V _ _ _ hg m a ha) h3
  rw [w962835, w369150]
  exact h4

end w439130.w893729.w657597
