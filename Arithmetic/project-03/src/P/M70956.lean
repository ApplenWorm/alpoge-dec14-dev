import P.M76195
import P.M33113

namespace w277889

open MvPolynomial

private theorem w861936 {σ : Type} [Fintype σ] {H : Set (σ → ℂ)} {a b : MvPowerSeries σ ℂ}
    {F : (σ → ℂ) → ℂ} (ha : w935909 H a F) (hb : w935909 H b F) (hH : IsOpen H) (w713276 : H.Nonempty)
    (hs : ∀ ξ ∈ H, ∀ t : ℝ, (fun j => ξ j + t) ∈ H) : a = b := by
  refine sub_eq_zero.1 (w935909.v500185 (fun ξ hξ => ?_) hH w713276 hs)
  simpa only [map_sub, sub_mul, sub_self] using (ha ξ hξ).sub (hb ξ hξ)

theorem System.w738919 {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} (X : System σ ι S B)
    (w713276 : X.domain.Nonempty) {o : S} {a : ι → MvPowerSeries σ ℂ}
    (ha : ∀ i, w935909 X.domain (a i) fun ξ => X.value o ξ i)
    (lin : ∀ s i, ∃ (c : ℂ) (j : ι), ∀ ξ ∈ X.domain, X.value o ξ i = c * X.value s ξ j)
    {G : MvPolynomial ι ℂ} {k : ℕ} (hG : G.IsHomogeneous k) : (∀ q ∈ X.v439092, eval q G = 0) ↔
      ∀ d : σ →₀ ℕ, d.degree ≤ B ^ 3 * k → MvPowerSeries.coeff d (aeval a G) = 0 := by
  have hs : ∀ η ∈ X.domain, ∀ t : ℝ, (fun j => η j + t) ∈ X.domain := fun η hη t => X.w270036 η hη t (by simp)
  refine ⟨fun h d _ => ?_, fun h => ?_⟩
  · rw [w935909.v500185 (a := aeval a G) (fun η hη => ?_) X.isOpen w713276 hs, map_zero]
    simpa only [h _ ⟨o, η, hη, 1, one_ne_zero, (one_smul _ _).symm⟩] using w935909.aeval ha G η hη
  classical
  choose c j e using lin
  let P : S → MvPolynomial ι ℂ := fun s => aeval (fun i => C (c s i) * MvPolynomial.X (j s i)) G
  have hP (s) : (P s).IsHomogeneous k := by
    simpa only [one_mul] using hG.aeval (fun i => C (c s i) * MvPolynomial.X (j s i)) fun i => (isHomogeneous_X ℂ (j s i)).C_mul (c s i)
  have h₁ (s) : ∀ ξ ∈ X.domain, eval (X.value s ξ) (P s) = eval (X.value o ξ) G := fun ξ hξ => by
    have := aeval_bind₁ (X.value s ξ) (fun i => C (c s i) * MvPolynomial.X (j s i)) G
    simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply, ← e s _ ξ hξ] at this
    exact this
  have h₂ (s) : aeval (X.w930249 s) (P s) = aeval a G := by
    refine w861936 (w935909.aeval (X.w877364 s) (P s)) (fun ξ hξ => ?_) X.isOpen w713276 hs
    simpa only [h₁ s ξ hξ] using w935909.aeval ha G ξ hξ
  have h₃ := X.w712243 (IsHomogeneous.prod Finset.univ P (fun _ => k) fun s _ => hP s) fun s d hd => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), map_mul, h₂, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [h p.1 (le_trans ?_ (hd.trans ?_)), zero_mul]
    · rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, map_add]
      exact Nat.le_add_right _ _
    · rw [Finset.sum_const, smul_eq_mul, pow_succ B 2, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ X.w323271)
  obtain ⟨w545084, h₀⟩ := w713276
  have h₄ := X.v754373 ⟨_, o, w545084, h₀, 1, one_ne_zero, rfl⟩ h₃ o
  rw [map_prod, Finset.prod_eq_zero_iff] at h₄
  obtain ⟨s, -, h₄⟩ := h₄
  rintro _ ⟨t, ξ, hξ, b, -, rfl⟩
  obtain ⟨η, hη, b', -, e₁⟩ := X.conjugate t o ξ hξ
  obtain ⟨ζ, hζ, b'', -, e₂⟩ := X.conjugate s o η hη
  have h₅ := w935909.aeval (X.w877364 o) (P s) ζ hζ
  simp only [h₄, map_zero, zero_mul] at h₅
  rw [e₁, smul_smul, w310208 hG, ← h₁ s η hη, e₂, w310208 (hP s),
    h₅.unique hasSum_zero, mul_zero, mul_zero]

theorem w850556 {K σ ι : Type} [Field K] (s : K →+* ℂ) {a : ι → MvPowerSeries σ K} {y : ι → K}
    {k n : ℕ} (h : ∀ H : MvPolynomial ι K, H.IsHomogeneous k →
      (∀ d : σ →₀ ℕ, d.degree ≤ n → MvPowerSeries.coeff d (aeval a H) = 0) → eval y H = 0)
    {G : MvPolynomial ι ℂ} (hG : G.IsHomogeneous k) (hd : ∀ d : σ →₀ ℕ, d.degree ≤ n →
      MvPowerSeries.coeff d (aeval (fun i => MvPowerSeries.map s (a i)) G) = 0) : eval (s ∘ y) G = 0 := by
  let _ := s.toAlgebra
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have key (z : ℂ) (x : K) : φ (z * s x) = φ z * x := by
    rw [mul_comm, mul_comm (φ z)]
    exact φ.map_smul x z
  have := h (∑ m ∈ G.support, monomial m (φ (G.coeff m))) (.sum _ _ _ fun m hm => isHomogeneous_monomial _
    (by_contra fun n => mem_support_iff.1 hm (hG.coeff_eq_zero n))) fun d hn => by
      have := congrArg φ (hd d hn)
      rw [G.as_sum] at this
      simp only [map_sum, aeval_monomial, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        MvPowerSeries.coeff_C_mul, Finsupp.prod, ← map_pow, ← map_prod, MvPowerSeries.coeff_map, key, map_zero] at this ⊢
      exact this
  rw [G.as_sum]
  simpa only [map_sum, eval_monomial, Finsupp.prod, Function.comp, ← map_pow, ← map_prod, key] using this

end w277889
