module

public import P.M08598

public section

namespace w439130.w408040.w064542

open MvPolynomial

theorem w515586 {K : Type} [Field K] {n : ℕ} {α π : Type} {a N₀ m : ℕ}
    (ω : α → MvPolynomial (Fin n) K) (l : π → MvPolynomial (Fin n) K) (hω : ∀ e, (ω e).IsHomogeneous m)
    (hl : ∀ p, (l p).IsHomogeneous 1) (A : Fin a → α) (B : Fin N₀ → π) :
    (w153806 ω l A B).IsHomogeneous (N₀ + a * m) := by
  have h := (IsHomogeneous.prod Finset.univ (fun i => ω (A i)) (fun _ => m) fun i _ => hω (A i)).mul
    (IsHomogeneous.prod Finset.univ (fun j => l (B j)) (fun _ => 1) fun j _ => hl (B j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  rw [add_comm]
  exact h

theorem w722391 {K : Type} [Field K] {n : ℕ} {α π : Type} {a N₀ : ℕ} (G : Matrix (Fin n) (Fin n) K)
    (ω : α → MvPolynomial (Fin n) K) (l : π → MvPolynomial (Fin n) K) (A : Fin a → α) (B : Fin N₀ → π) :
    w153806 (fun e => subst G (ω e)) (fun p => subst G (l p)) A B = subst G (w153806 ω l A B) := by
  simp only [w153806, subst, map_mul, map_prod]

theorem w999888 {V Z Q Q' P R : ℝ} (n e f : ℕ) (hV : 0 ≤ V) (w512847 : 0 ≤ Z) (hQ' : 0 ≤ Q')
    (hP : 0 ≤ P) (w888738 : Z ≤ Q * P) (hQ : Q' ^ n = Q ^ e) (hB : Q' * V * Z ^ f ≤ R) :
    V ^ n * Z ^ (n * f + e) ≤ R ^ n * P ^ e := by
  have w307765 : 0 ≤ Q' * V * Z ^ f := by positivity
  calc V ^ n * Z ^ (n * f + e) = V ^ n * (Z ^ f) ^ n * Z ^ e := by rw [pow_add, mul_comm n f, pow_mul]; ring
    _ ≤ V ^ n * (Z ^ f) ^ n * (Q * P) ^ e :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w512847 w888738 e) (by positivity)
    _ = (Q' * V * Z ^ f) ^ n * P ^ e := by rw [mul_pow Q P, ← hQ]; ring
    _ ≤ R ^ n * P ^ e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w307765 hB n) (by positivity)

theorem w448962 (m N₀ : ℕ) : (m + 1) * (2 * N₀ + 1) - N₀ = N₀ + (2 * N₀ + 1) * m + 1 :=
  Nat.sub_eq_of_eq_add (by ring)

theorem w613469 : w713184 := by
  intro w755378 w142420 w092569 w725063 w876472 w606282 w350212 w422377 F _ _ r ι ρ deg hρ s n N₀ D τ hτ
  have hN : N₀ ≤ (s.m + 1) * (2 * N₀ + 1) := by nlinarith
  obtain ⟨Λ, hΛ, hB⟩ := w422377 F r ι ρ s n N₀ (2 * N₀ + 1) D τ hN
  refine ⟨Λ, hΛ, ?_⟩
  intro v z y b b₀ w996693 htan hzb hmax w618899
  obtain ⟨G, c, w740289, w557112⟩ := w755378 F v r n z y b w618899 hzb
  obtain ⟨hrank, hconj⟩ := w606282 F n (N₀ + (2 * N₀ + 1) * s.m) D τ hτ
  have w867311 := w142420 F r ι ρ deg hρ n z y G c htan
  have w395151 : ∀ j l, v ((fun j => ∑ k, G j k • y k + c j • z) j l) ≤ 1 := by
    intro j l
    simpa [Finset.sum_apply, smul_eq_mul] using w740289 j l
  obtain ⟨hB₁, hB₂⟩ := hB v z _ b b₀ w996693 w867311 hzb hmax w395151
  obtain ⟨hdir, w745081⟩ := w092569 F r ι ρ s n z y G c b₀ htan
  have w728137 : ∀ k, (w153806 (w043340 s z y b₀) (w352313 z y) (w996693 k).1 (w996693 k).2).IsHomogeneous
      (N₀ + (2 * N₀ + 1) * s.m) := fun k =>
    w515586 _ _ (w725063 F r ι ρ s n z y b₀) (w876472 F r n z y).1 _ _
  have hΔ : (w459914 τ fun k => w153806 (w043340 s z (fun j => ∑ k, G j k • y k + c j • z) b₀)
      (w352313 z (fun j => ∑ k, G j k • y k + c j • z)) (w996693 k).1 (w996693 k).2).det =
      LinearMap.det (w185053 G.transpose (N₀ + (2 * N₀ + 1) * s.m)) *
        (w459914 τ fun k => w153806 (w043340 s z y b₀) (w352313 z y) (w996693 k).1 (w996693 k).2).det := by
    rw [← hconj G.transpose _ w728137]
    congr 2
    funext k
    rw [← w722391]
    congr 1
    · funext e; exact hdir e
    · funext p; exact w745081 p
  have w462571 : v (LinearMap.det (w185053 G.transpose (N₀ + (2 * N₀ + 1) * s.m))) ^ n =
      v G.det ^ ((N₀ + (2 * N₀ + 1) * s.m) * D) := by
    rw [← map_pow, w350212 F n _ G.transpose, hrank, Matrix.det_transpose, map_pow]
  have hP : 0 ≤ ⨆ I, v (w078202 z y I) := Real.iSup_nonneg fun I => v.nonneg _
  rw [hΔ, map_mul, w448962] at hB₁ hB₂
  have w354342 : ∀ R : ℝ, (R * v (z b₀) ^ ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) ^ n =
      R ^ n * v (z b₀) ^ (n * ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) := fun R => by
    rw [mul_pow, ← pow_mul, mul_comm _ n]
  refine ⟨?_, fun hna => ?_⟩
  · rw [← w354342]
    exact w999888 n _ _ (v.nonneg _) (v.nonneg _) (v.nonneg _) hP w557112 w462571 hB₁
  · rw [← w354342]
    exact w999888 n _ _ (v.nonneg _) (v.nonneg _) (v.nonneg _) hP w557112 w462571 (hB₂ hna)

end w439130.w408040.w064542
