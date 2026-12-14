module
public import P.M79703
public import P.M47205
public import P.M05352
public import P.M06472


@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section w270703

variable {Ω : Type} [Field Ω] (N : Ω → ℝ) (c : ℝ)

private noncomputable def w909362 (hc : 1 < c) (h1 : N 1 = 1)
    (hpos : ∀ z, z ≠ 0 → 0 < N z) (hmul : ∀ x y, N (x * y) = N x * N y)
    (w081924 : ∀ x y, N (x + y) ≤ max (N x) (N y)) : AddValuation Ω (WithTop ℝ) :=
  AddValuation.of (fun z => if z = 0 then ⊤ else ((-Real.logb c (N z) : ℝ) : WithTop ℝ))
    (by simp) (by simp [h1])
    (by
      intro x y
      by_cases hxy : x + y = 0
      · simp [hxy]
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      simp only [hx, hy, hxy, ↓reduceIte]
      rw [← WithTop.coe_min, WithTop.coe_le_coe, min_le_iff]
      rcases le_total (N x) (N y) with h | h
      · right
        have := w081924 x y
        rw [max_eq_right h] at this
        exact neg_le_neg (Real.logb_le_logb_of_le hc (hpos _ hxy) this)
      · left
        have := w081924 x y
        rw [max_eq_left h] at this
        exact neg_le_neg (Real.logb_le_logb_of_le hc (hpos _ hxy) this))
    (by
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      simp only [hx, hy, mul_eq_zero, or_self, ↓reduceIte, hmul]
      rw [Real.logb_mul (hpos x hx).ne' (hpos y hy).ne', neg_add, WithTop.coe_add])

private lemma w605164 {hc : 1 < c} {h1 : N 1 = 1}
    {hpos : ∀ z, z ≠ 0 → 0 < N z} {hmul : ∀ x y, N (x * y) = N x * N y}
    {w081924 : ∀ x y, N (x + y) ≤ max (N x) (N y)} (z : Ω) :
    w909362 N c hc h1 hpos hmul w081924 z =
      if z = 0 then ⊤ else ((-Real.logb c (N z) : ℝ) : WithTop ℝ) :=
  rfl

private lemma w748777 {hc : 1 < c} {h1 : N 1 = 1}
    {hpos : ∀ z, z ≠ 0 → 0 < N z} {hmul : ∀ x y, N (x * y) = N x * N y}
    {w081924 : ∀ x y, N (x + y) ≤ max (N x) (N y)} {z : Ω} (hz : z ≠ 0) :
    w909362 N c hc h1 hpos hmul w081924 z = ((-Real.logb c (N z) : ℝ) : WithTop ℝ) := by
  simp only [w605164, hz, ↓reduceIte]

private lemma w380404 {hc : 1 < c} {h1 : N 1 = 1}
    {hpos : ∀ z, z ≠ 0 → 0 < N z} {hmul : ∀ x y, N (x * y) = N x * N y}
    {w081924 : ∀ x y, N (x + y) ≤ max (N x) (N y)} {z : Ω} (hz : N z < 1) :
    0 < w909362 N c hc h1 hpos hmul w081924 z := by
  by_cases h : z = 0
  · simp only [w605164, h, ↓reduceIte]
    exact WithTop.coe_lt_top 0
  rw [w748777 N c h, ← WithTop.coe_zero, WithTop.coe_lt_coe, neg_pos]
  exact Real.logb_neg hc (hpos z h) hz

private lemma w171035 {hc : 1 < c} {h1 : N 1 = 1}
    {hpos : ∀ z, z ≠ 0 → 0 < N z} {hmul : ∀ x y, N (x * y) = N x * N y}
    {w081924 : ∀ x y, N (x + y) ≤ max (N x) (N y)} (h0 : N 0 = 0) {z : Ω}
    (hz : 0 ≤ w909362 N c hc h1 hpos hmul w081924 z) : N z ≤ 1 := by
  by_cases h : z = 0
  · rw [h, h0]
    exact zero_le_one
  rw [w748777 N c h, ← WithTop.coe_zero, WithTop.coe_le_coe, neg_nonneg] at hz
  exact (Real.logb_nonpos_iff hc (hpos z h)).1 hz

end w270703

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem w807798 {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : w432164 w σ) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra L Ω)
      (ν : AddValuation Ω (WithTop ℝ)) (σ' : Ω ≃+* Ω),
      (∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((w698702 w y : ℝ) : WithTop ℝ)) ∧
      (∀ y : L, σ' (algebraMap L Ω y) = algebraMap L Ω (σ y)) ∧
      (∀ z, ν (σ' z) = ν z) ∧ ∀ z, 0 ≤ ν z → 0 < ν (σ' z - z) := by
  obtain ⟨K, _, _, _, _, c, q, w273112, hc, hnorm, w807033, hiso, w660186, ⟨n, hn, hper⟩, hq, w613992⟩ :=
    w162924 hσ
  obtain ⟨σ', hσ', hfix⟩ := w851324 hiso w660186 hn hper
  let _ : Algebra L (AlgebraicClosure K) :=
    ((algebraMap K (AlgebraicClosure K)).comp (algebraMap L K)).toAlgebra
  have h0 : spectralNorm K (AlgebraicClosure K) 0 = 0 := spectralNorm_zero
  have h1 : spectralNorm K (AlgebraicClosure K) 1 = 1 := spectralNorm_one
  have hpos : ∀ z : AlgebraicClosure K, z ≠ 0 → 0 < spectralNorm K (AlgebraicClosure K) z :=
    fun z hz => spectralNorm_zero_lt hz (Algebra.IsAlgebraic.isAlgebraic z)
  have hmul : ∀ x y : AlgebraicClosure K, spectralNorm K (AlgebraicClosure K) (x * y) =
      spectralNorm K (AlgebraicClosure K) x * spectralNorm K (AlgebraicClosure K) y :=
    fun x y => spectralAlgNorm_mul x y
  have w081924 : ∀ x y : AlgebraicClosure K, spectralNorm K (AlgebraicClosure K) (x + y) ≤
      max (spectralNorm K (AlgebraicClosure K) x) (spectralNorm K (AlgebraicClosure K) y) :=
    isNonarchimedean_spectralNorm
  have hsub : ∀ x y : AlgebraicClosure K, spectralNorm K (AlgebraicClosure K) (x - y) ≤
      max (spectralNorm K (AlgebraicClosure K) x) (spectralNorm K (AlgebraicClosure K) y) := by
    intro x y
    rw [sub_eq_add_neg, ← spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic y)]
    exact w081924 x (-y)
  have w124770 : ∀ z, spectralNorm K (AlgebraicClosure K) (σ' z) = spectralNorm K (AlgebraicClosure K) z :=
    w037739 hiso σ' hσ'
  refine ⟨AlgebraicClosure K, inferInstance, inferInstance, inferInstance,
    w909362 (spectralNorm K (AlgebraicClosure K)) c hc h1 hpos hmul w081924, σ', ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [w748777 _ c ((map_ne_zero _).2 hy)]
    have hy' : spectralNorm K (AlgebraicClosure K) (algebraMap L (AlgebraicClosure K) y) =
        c ^ (-w698702 w y) := by
      change spectralNorm K (AlgebraicClosure K)
        (algebraMap K (AlgebraicClosure K) (algebraMap L K y)) = _
      rw [spectralNorm_extends, hnorm y hy]
    rw [hy', ← Real.rpow_intCast, Real.logb_rpow (by linarith) hc.ne', Int.cast_neg, neg_neg]
  · intro y
    change σ' (algebraMap K (AlgebraicClosure K) (algebraMap L K y)) =
      algebraMap K (AlgebraicClosure K) (algebraMap L K (σ y))
    rw [hσ', w807033]
  · intro z
    by_cases hz : z = 0
    · rw [hz, map_zero]
    rw [w748777 _ c hz, w748777 _ c ((map_ne_zero σ').2 hz), w124770]
  · intro z hz
    have w922698 := w171035 _ c h0 hz
    apply w380404
    rcases w619212 hq w613992 w922698 with h | ⟨m, ζ, hm, hζ, w752278⟩
    · calc spectralNorm K (AlgebraicClosure K) (σ' z - z)
          ≤ max (spectralNorm K (AlgebraicClosure K) (σ' z)) (spectralNorm K (AlgebraicClosure K) z) :=
            hsub _ _
        _ < 1 := by rw [w124770, max_self]; exact h
    · have w330904 : σ' z - z = σ' (z - ζ) - (z - ζ) := by
        rw [map_sub, hfix m ζ hm hζ]
        ring
      rw [w330904]
      calc spectralNorm K (AlgebraicClosure K) (σ' (z - ζ) - (z - ζ))
          ≤ max (spectralNorm K (AlgebraicClosure K) (σ' (z - ζ)))
              (spectralNorm K (AlgebraicClosure K) (z - ζ)) := hsub _ _
        _ < 1 := by rw [w124770, max_self]; exact w752278

end w387988
