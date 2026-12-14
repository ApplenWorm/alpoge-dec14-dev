module
public import P.M16869

@[expose] public section

noncomputable section
namespace w439130.V.v801307
open MvPolynomial

namespace w966555

theorem w499047 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (v : γ ⊕ ι) :
    w021680 c x (X v) = Sum.elim c x v := by
  simp [w021680]

theorem w435152 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : ℤ) :
    w021680 c x (C a) = a := by
  simp [w021680]

theorem w729539 {γ ι φ : Type} (P : MvPolynomial (γ ⊕ ι) ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ Q : MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ,
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : v810589 ι φ → R) (c : γ → R) (t : ι → R),
        (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
          w021680 c' x Q = (c' none * x (.inl none)) ^ K * w021680 c t P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun K _ => ⟨C a * (X (.inl none) * X (.inr (.inl none))) ^ K, ?_⟩⟩
    intro R _ c' x c t _ _
    simp only [map_mul, map_pow, w499047, w435152, Sum.elim_inl, Sum.elim_inr]
    ring
  | add p q hp hq =>
    obtain ⟨w646443, w344882⟩ := hp
    obtain ⟨w432737, w841292⟩ := hq
    refine ⟨max w646443 w432737, fun K hK => ?_⟩
    obtain ⟨w472213, hQp⟩ := w344882 K ((le_max_left _ _).trans hK)
    obtain ⟨Qq, hQq⟩ := w841292 K ((le_max_right _ _).trans hK)
    refine ⟨w472213 + Qq, fun R _ c' x c t hc hx => ?_⟩
    rw [map_add, map_add, hQp R c' x c t hc hx, hQq R c' x c t hc hx, mul_add]
  | mul_X p v hp =>
    obtain ⟨K₀, hK₀⟩ := hp
    refine ⟨K₀ + 1, fun K hK => ?_⟩
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    obtain ⟨Q, hQ⟩ := hK₀ K' (by omega)
    rcases v with g | l
    · refine ⟨Q * X (.inl (some g)) * X (.inr (.inl none)), fun R _ c' x c t hc hx => ?_⟩
      simp only [map_mul, hQ R c' x c t hc hx, w499047, Sum.elim_inl, Sum.elim_inr, hc]
      ring
    · refine ⟨Q * X (.inr (.inl (some l))) * X (.inl none), fun R _ c' x c t hc hx => ?_⟩
      simp only [map_mul, hQ R c' x c t hc hx, w499047, Sum.elim_inl, Sum.elim_inr, hx]
      ring

theorem w582813 {γ ι φ κ : Type} [Fintype κ] (P : κ → MvPolynomial (γ ⊕ ι) ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ Q : κ → MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ,
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : v810589 ι φ → R) (c : γ → R) (t : ι → R),
        (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
          ∀ k, w021680 c' x (Q k) = (c' none * x (.inl none)) ^ K * w021680 c t (P k) := by
  choose K₀ hK₀ using fun k => w729539 (φ := φ) (P k)
  refine ⟨Finset.univ.sup K₀, fun K hK => ?_⟩
  choose Q hQ using fun k => hK₀ k K ((Finset.le_sup (Finset.mem_univ k)).trans hK)
  exact ⟨Q, fun R _ c' x c t hc hx k => hQ k R c' x c t hc hx⟩

theorem w663411 {γ ι ζ φ : Type} (𝒜 : v748001 γ ι ζ φ) (hW : 𝒜.W.natDegree = 1)
    {R : Type} [CommRing R] (c : γ → R) (t : ι → R) (Θ : R) (h : w930919 c t Θ 𝒜.W = 0)
    (q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    w930919 c t Θ q = w021680 c t (q.eval (-𝒜.W.coeff 0)) := by
  have h1 : 𝒜.W.coeff 1 = 1 := by
    have := 𝒜.monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hW] at this
  have hΘ : Θ = w021680 c t (-𝒜.W.coeff 0) := by
    rw [w930919, Polynomial.eq_X_add_C_of_natDegree_le_one hW.le, h1] at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X, map_one,
      one_mul] at h
    rw [map_neg]
    linear_combination h
  rw [hΘ, w930919, Polynomial.eval₂_at_apply]

theorem w546326 {R : Type} [CommRing R] {d u n a b : R} (hd : IsUnit d) (hu : IsUnit u) (hn : u * n = d * b) :
    d * a = n ↔ u * a = b := by
  constructor
  · intro h
    apply hd.mul_left_cancel
    linear_combination u * h + hn
  · intro h
    apply hu.mul_left_cancel
    linear_combination d * h - hn

theorem w905933 {R : Type} [CommRing R] {d u s n a m v : R} (hd : IsUnit d) (hus : IsUnit (u * s))
    (hn : u * s * n = d * (m * s - u * v)) : d * a = n ↔ m * s = u * (v + a * s) := by
  rw [w546326 hd hus hn]
  constructor <;> intro h <;> linear_combination -h

end w966555

open w966555 in
theorem w645073 : w213646 := by
  intro γ ι ζ φ _ _ 𝒜 A e hW
  classical
  obtain ⟨K₁, h₁⟩ := w729539 (φ := φ) 𝒜.D
  obtain ⟨K₂, h₂⟩ := w729539 (φ := φ) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0))
  obtain ⟨K₃, h₃⟩ := w582813 (φ := φ) fun f => (𝒜.β f).eval (-𝒜.W.coeff 0)
  obtain ⟨w241775, h₄⟩ := w582813 (φ := φ) fun w379032 : φ × ζ =>
    (𝒜.z w379032.1 w379032.2).eval (-𝒜.W.coeff 0)
  obtain ⟨w506343, h₅⟩ := w582813 (φ := φ) fun f =>
    𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)
  set K := K₁ + K₂ + K₃ + w241775 + w506343 with hK
  obtain ⟨w475032, hD⟩ := h₁ K (by omega)
  obtain ⟨w284578, hP⟩ := h₂ K (by omega)
  obtain ⟨w260298, hB⟩ := h₃ K (by omega)
  obtain ⟨w603599, w512847⟩ := h₄ K (by omega)
  obtain ⟨w730869, hE⟩ := h₅ K (by omega)
  refine ⟨(X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * w475032 * (∏ f, w260298 f) *
        (∏ f, (X (.inr (v810589.v796865 f true)) * X (.inr (v810589.v796865 f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (v810589.v796865 f true)) ^ A * w730869 f),
    X (.inl none) * X (.inr (.inl none)) * w284578 * w475032 * (∏ f, w260298 f) *
      (∏ f, (X (.inr (v810589.v796865 f true)) * X (.inr (v810589.v796865 f false)))) *
      X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e,
    fun l => Option.elim l
      ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
        (X (.inr (.inl none)) ^ A * w475032 * (∏ f, w260298 f) *
          (∏ f, (X (.inr (v810589.v796865 f true)) * X (.inr (v810589.v796865 f false)))) *
          X (.inr (.inr (.inr 1)))) *
        (X (.inr (.inr (.inr 1))) *
            ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (v810589.v796865 f true)) ^ A * w730869 f -
          X (.inr (.inr (.inr 0))) *
            ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (v810589.v796865 f false)) ^ A * w730869 f))
      fun w031677 => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
        (X (.inr (.inl none)) ^ A * (∏ f, w260298 f) *
          (∏ f, (X (.inr (v810589.v796865 f true)) * X (.inr (v810589.v796865 f false)))) *
          X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (v810589.v796865 f true)) ^ A * w730869 f) *
        (X (.inr (v810589.v796865 w031677.1 w031677.2.1)) * w603599 (w031677.1, w031677.2.2)),
    fun R _ c' x => ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩⟩
  · simp only [map_mul, map_pow, w499047, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have w432456 := w663411 𝒜 hW c t Θ hΘ
    have w328628 : ∀ j s, w021680 c' x (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (v810589.v796865 f s)) ^ A * w730869 f) =
        (c' none * x (.inl none)) ^ K *
          w604323 A x (w021680 c t 𝒜.D) (fun f => w021680 c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, w499047, Sum.elim_inr, hE R c' x c t hc hx, map_prod, w604323,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [w432456, map_mul, map_pow, map_prod, w499047, Sum.elim_inl, Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, w328628]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
          true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, w499047, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            w512847 R c' x c t hc hx, w328628] at h'
          exact (w546326 hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, w499047, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, w328628] at h'
          exact (w905933 hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, w499047, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, w328628]
          exact (w905933 hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, w499047, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            w512847 R c' x c t hc hx, w328628]
          exact (w546326 hu hD' (by ring)).mpr (hs f s i)

end w439130.V.v801307
