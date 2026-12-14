module

public import P.M08949
public import P.M43637
public import P.M24226
public import P.M97641

@[expose] public section

namespace w920300.v850939

open w883580 w883580.Field.v690086
open scoped NNReal

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w785430 {w : w178017 L} {σ : Type} [Fintype σ] [DecidableEq σ] {sc : w816080} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.w464112 sc (q α) (a α)}
    {R R' D D' ε ε' : ℝ} (w513829 : w089674 w J R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    w089674 w J R' D' ε' := by
  intro X hX
  obtain ⟨y, hy, hd⟩ := w513829 X hX
  exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hR, hy.ht.trans hD⟩,
    hd.trans (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))⟩

noncomputable def w443879 (h η : ℝ) (K s w162143 : ℕ) : ℝ :=
  h * Real.exp ((((K : ℤ) - s - w162143 : ℤ) : ℝ) * η)

theorem w790696 {K s w162143 : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (G : ℤ → ℕ)
    (hG : ∀ k, G k ≠ 0 → 0 ≤ k ∧ k < w162143) (hs : s + w162143 ≤ K) :
    w189047.w321324 (w189047.w225257 (w556788 K s (v952861 w162143 G))) h η =
      w189047.w321324 (w189047.w225257 G) (w443879 h η K s w162143) η := by
  have e : v952861 w162143 G = fun j : ℕ => G ((w162143 : ℤ) - 1 - j) := rfl
  rw [e, w370397 K s w162143 G hG hs, w443879, ← w368757 (w189047.w225257 G) hh hη]
  rfl

theorem w343274 (D : w939313 F) (e : ι → F) (num start : ι → ℕ) (w501155 : ι → (L ≃ₐ[ℚ] L))
    {K w162143 : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < w162143) (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < w162143)
    (hs : ∀ k, start k + w162143 ≤ K) (k : ι) (a : F) (r : Fin (D.Q (num k)))
    (ν : Fin (D.w176945 (num k)) ⊕ Fin (D.w708367 (num k))) (τ' : L ≃ₐ[ℚ] L) :
    w189047.w321324 (w189047.w225257 (w556788 K (start k) (w464526 L D num w501155 w162143 ⟨k, a, r, ν⟩ τ'))) h η =
      w189047.w321324 (w189047.w225257 (w154273 L (D.g (num k)) (D.g' (num k)) (w501155 k) ν τ'))
        (w443879 h η K (start k) w162143) η := by
  have hG : ∀ i, w154273 L (D.g (num k)) (D.g' (num k)) (w501155 k) ν τ' i ≠ 0 → 0 ≤ i ∧ i < w162143 := by
    intro i hi
    rcases ν with t | t
    · simp only [w154273] at hi
      split_ifs at hi with hτ
      · exact hg _ _ _ hi
      · exact absurd rfl hi
    · exact hg' _ _ _ _ hi
  have w513829 : w464526 L D num w501155 w162143 ⟨k, a, r, ν⟩ τ' =
      v952861 w162143 (w154273 L (D.g (num k)) (D.g' (num k)) (w501155 k) ν τ') := by
    rcases ν with t | t
    · simp only [w464526, w154273]
      split_ifs <;> rfl
    · rfl
  rw [w513829]
  exact w790696 hh hη _ hG (hs k)

def w796679 (D : w939313 F) (num : ι → ℕ) :
    (Σ b : (Σ k : ι, F × Fin (D.Q (num k))), Fin (D.w176945 (num b.1)) ⊕ Fin (D.w708367 (num b.1))) ≃ w351597 D num where
  toFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩
  invFun n := ⟨⟨n.1, n.2.1, n.2.2.1⟩, n.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem w779068 {w : w178017 L} {σ : Type} [Fintype σ] [DecidableEq σ] {sc : w816080} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a a' : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (w824370 : a = a') {R D ε : ℝ}
    (hP : ∀ J' : ∀ α, w.w464112 sc (q α) (a' α), w089674 w J' R D ε) (J : ∀ α, w.w464112 sc (q α) (a α)) :
    w089674 w J R D ε := by
  subst w824370
  exact hP J

theorem w785982 (D : w939313 F) (e : ι → F) (num start : ι → ℕ) (w501155 : ι → (L ≃ₐ[ℚ] L))
    {K w162143 : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < w162143) (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < w162143)
    (hs : ∀ k, start k + w162143 ≤ K) (w : w178017 L) (sc : w816080) (q : ℕ) [NeZero q] {R ε : ℝ}
    (w861256 : ι → ℝ)
    (hcol : ∀ k, ∀ J : ∀ ν : Fin (D.w176945 (num k)) ⊕ Fin (D.w708367 (num k)), w.w464112 sc ((fun _ => q) ν)
        fun τ' => w189047.w321324 (w189047.w225257 (w154273 L (D.g (num k)) (D.g' (num k)) (w501155 k) ν τ'))
          (w443879 h η K (start k) w162143) η,
      w089674 w J R (w861256 k) ε)
    (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hRT : (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * R ≤ sc.T)
    (hN : (Fintype.card (w351597 D num) : ℝ) ≤ sc.T) (w916902 : w.w809109 ^ 10 ≤ sc.T)
    (hΛ : sc.T ^ 40 ≤ sc.ω.Λ)
    (J : ∀ n : w351597 D num, w.w464112 sc ((fun _ => q) n) fun τ' =>
      w189047.w321324 (w189047.w225257 (w556788 K (start n.1) (w464526 L D num w501155 w162143 n τ'))) h η) :
    w089674 w J (2 * w.w809109 * Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) * R + 1)
      (∑ k, (Fintype.card F * D.Q (num k) : ℕ) * w861256 k + w.w809109 * sc.T ^ 3)
      (4 * w.w809109 * (ε + 1 / sc.T)) := by
  have hb : ∀ b : (Σ k : ι, F × Fin (D.Q (num k))),
      w089674 w (fun ν : Fin (D.w176945 (num b.1)) ⊕ Fin (D.w708367 (num b.1)) => J (w796679 D num ⟨b, ν⟩)) R (w861256 b.1) ε := by
    rintro ⟨k, x, r⟩
    refine w779068 L (a' := fun ν τ' => w189047.w321324 (w189047.w225257
      (w154273 L (D.g (num k)) (D.g' (num k)) (w501155 k) ν τ')) (w443879 h η K (start k) w162143) η) ?_ (hcol k) _
    funext ν τ'
    exact w343274 L D e num start w501155 hh hη hg hg' hs k x r ν τ'
  have hN' : (Fintype.card (Σ b : (Σ k : ι, F × Fin (D.Q (num k))),
      Fin (D.w176945 (num b.1)) ⊕ Fin (D.w708367 (num b.1))) : ℝ) ≤ sc.T := by
    rw [Fintype.card_congr (w796679 D num)]
    exact hN
  have hS := w143561 w (fun b ν => J (w796679 D num ⟨b, ν⟩)) (fun b => w861256 b.1) hR hε hRT hN' w916902 hΛ hb
  have hsum : ∑ b : (Σ k : ι, F × Fin (D.Q (num k))), w861256 b.1 =
      ∑ k, ((Fintype.card F * D.Q (num k) : ℕ) : ℝ) * w861256 k := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at hS
  exact w416829.w489257 (w796679 D num) J hS

end w920300.v850939
