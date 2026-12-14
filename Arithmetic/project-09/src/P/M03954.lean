module
public import P.M00728
public import P.M35996
public import P.M12284

@[expose] public section

noncomputable section
namespace w439130.V.w214750.w772755
open Matrix w439130.V.w618655 w439130.V.w618655.Field w439130.V.v651840 w439130.V.w564828.w501200.v265048

private theorem w968506 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hg : g ≤ g') (h : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

private theorem w254578 {G G' : ℕ → ℕ} (hG : Lift G G') (hL : v074912.v602443 G) (X : w289150) (g : ℕ)
    (hX : X.v074912 g) {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι X.K)
    (hcard : Fintype.card ι ≤ g)
    (hM : ∀ i j, w854558 g X.y (M i j)) : w854558 (G' g) X.y M.det := by
  have hS : v686540 g X.tov386368 X.y X.c X.w := hX
  let E : w198150 := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hS.indep }
  have h : w854558 (G g) E.y M.det := (hL.2.1 E g ι).2 M hcard hM
  have hle : G g ≤ G' g := (hG.1.w324033 (i := 1) (j := 99) (by norm_num) le_rfl).trans (hG.2 g)
  exact w968506 hle h

theorem w802301 : w203980 := by
  intro w354342 G G' hG hL X b r g t D v hX w751357 hD hDf w573381 hvt
  classical
  have hXD : w850248.w101243 X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have w100907 : ∀ d : Derivation ℚ X.K X.K, (∀ x ∈ X.κ, d x = 0) →
      ∀ y, d y = ∑ j, d (X.T j) * X.D j y := by
    intro d hd y
    have h := DFunLike.congr_fun (w354342 X.K X.κ X.s X.T X.D X.basis hXD d hd) y
    rw [w910200] at h
    simpa using h
  let w : Fin b ⊕ Fin r → Derivation ℚ X.K X.K := Sum.elim D v
  have w171187 : ∀ c, ∀ x ∈ X.κ, w c x = 0 := by
    rintro (a | m) x hx
    exacts [hD.1 a x hx, w573381.1 m x hx]
  have hw : ∀ c y, w c y = ∑ j, w c (X.T j) * X.D j y := fun c y => w100907 (w c) (w171187 c) y
  let e : Fin b ⊕ Fin r ≃ Fin X.s := finSumFinEquiv.trans (finCongr w751357)
  let N : Matrix (Fin b ⊕ Fin r) (Fin b ⊕ Fin r) X.K := of fun c c' => w c (X.T (e c'))
  refine ⟨N.det, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨y, hy0, hy⟩ := (Matrix.exists_vecMul_eq_zero_iff).mpr h0
    have hsum : ∀ x, ∑ c, y c * w c x = 0 := by
      intro x
      have h1 : ∀ c, w c x = ∑ c', N c c' * X.D (e c') x := by
        intro c
        rw [hw c x, ← e.sum_comp]
        rfl
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c' _ => ?_
      have h2 : (y ᵥ* N) c' = 0 := by rw [hy]; rfl
      simp only [vecMul, dotProduct] at h2
      calc ∑ c, y c * (N c c' * X.D (e c') x) = (∑ c, y c * N c c') * X.D (e c') x := by
            rw [Finset.sum_mul]; simp only [mul_assoc]
        _ = 0 := by rw [h2, zero_mul]
    have hl : ∀ a, y (Sum.inl a) = 0 := by
      intro a
      have h := hsum (t a)
      simpa [Fintype.sum_sum_type, w, hD.2, hvt] using h
    have hr : ∀ m, y (Sum.inr m) = 0 := by
      refine Fintype.linearIndependent_iff.mp w573381.2.1 (fun m => y (Sum.inr m)) ?_
      ext x
      have h := hsum x
      rw [w910200]
      simpa [Fintype.sum_sum_type, w, hl] using h
    exact hy0 (funext fun c => by cases c with | inl a => exact hl a | inr m => exact hr m)
  · have hS : v686540 g X.tov386368 X.y X.c X.w := hX
    have hs : X.s ≤ g := by have := hS.card_le; omega
    refine w254578 hG hL X g hX N (by simp; omega) ?_
    rintro (a | m) c'
    · exact hDf.2.2 a _
    · exact w573381.2.2 m _
  · intro ξ E hE B hB
    have hcard : Nat.card ↥(Set.range B)ᶜ = r := by
      have h1 := Nat.card_congr (Equiv.Set.sumCompl (Set.range B))
      rw [Nat.card_sum, ← Nat.card_congr (Equiv.ofInjective B hB)] at h1
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h1 ⊢
      omega
    let w164545 : ↥(Set.range B)ᶜ ≃ Fin r :=
      (Fintype.equivFin _).trans (finCongr (by rw [← Nat.card_eq_fintype_card]; exact hcard))
    let σ : Fin b ⊕ Fin r ≃ Fin X.s :=
      (Equiv.sumCongr (Equiv.ofInjective B hB) w164545.symm).trans (Equiv.Set.sumCompl (Set.range B))
    have hσ : ∀ a, σ (Sum.inl a) = B a := fun a => by simp [σ]
    let B' : Fin r → Fin X.s := fun m => σ (Sum.inr m)
    refine ⟨B', fun τ hτ => ?_⟩
    let u : Fin b ⊕ Fin r → X.K := Sum.elim τ (ξ ∘ B')
    have w079977 : ∀ m a, v m (τ a) = 0 := fun m a =>
      w333748 X.κ t (v m) (w573381.1 m) (hvt m) (hτ a)
    have h1 : w693344 D τ * w693344 v (ξ ∘ B') = (of fun c i => w c (u i) / u i).det := by
      have h : (of fun c i => w c (u i) / u i) = fromBlocks (of fun a a' => D a (τ a') / τ a')
          (of fun a m => D a (ξ (B' m)) / ξ (B' m)) 0
          (of fun m m' => v m (ξ (B' m')) / ξ (B' m')) := by
        ext (a | m) (a' | m') <;> simp [w, u, w079977]
      rw [h, det_fromBlocks_zero₂₁]
      rfl
    have h2 : (of fun c i => w c (u i) / u i) = N * of fun c i => X.D (e c) (u i) / u i := by
      ext c i
      rw [mul_apply]
      simp only [of_apply, N]
      rw [hw c (u i), Finset.sum_div, ← e.sum_comp]
      exact Finset.sum_congr rfl fun c' _ => by ring
    let Q : Matrix (Fin X.s) (Fin X.s) X.K := of fun j k => X.D j (ξ k) / ξ k
    let P : Matrix (Fin X.s) (Fin X.s) X.K := of fun i k => E i (X.T k)
    have hPQ : P * Q = 1 := by
      ext i l
      rw [mul_apply]
      simp only [P, Q, of_apply]
      have h := hE.2 i l
      rw [w100907 (E i) (hE.1 i) (ξ l), Finset.sum_div] at h
      rw [one_apply, ← h]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hQP : Q * P = 1 := _root_.mul_eq_one_comm.mp hPQ
    have hDE : ∀ j y, X.D j y = ∑ k, Q j k * E k y := by
      intro j y
      calc X.D j y = ∑ k, (1 : Matrix (Fin X.s) (Fin X.s) X.K) j k * X.D k y := by simp [one_apply]
        _ = ∑ k, (Q * P) j k * X.D k y := by rw [hQP]
        _ = ∑ k, Q j k * E k y := by
          simp only [mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [w100907 (E k) (hE.1 k) y, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [P, of_apply]
          ring
    let w274090 : Matrix (Fin b ⊕ Fin r) (Fin b ⊕ Fin r) X.K := of fun c i => E (σ c) (u i) / u i
    have h3 : (of fun c i => X.D (e c) (u i) / u i) = Q.submatrix e σ * w274090 := by
      ext c i
      rw [mul_apply]
      simp only [of_apply, submatrix_apply, w274090]
      rw [hDE (e c) (u i), Finset.sum_div, ← σ.sum_comp]
      refine Finset.sum_congr rfl fun c' _ => ?_
      simp only [Q, of_apply]
      ring
    have h4 : w274090.det = w693344 (E ∘ B) τ := by
      have h : w274090 = fromBlocks (of fun a a' => E (B a) (τ a') / τ a') 0
          (of fun m a' => E (B' m) (τ a') / τ a') 1 := by
        ext (a | m) (a' | m')
        · simp [w274090, u, hσ]
        · simp only [w274090, u, of_apply, Sum.elim_inr, Function.comp_apply, B', fromBlocks_apply₁₂,
            Matrix.zero_apply]
          rw [hE.2]
          simp [σ.injective.eq_iff]
        · simp [w274090, u, B']
        · simp only [w274090, u, of_apply, Sum.elim_inr, Function.comp_apply, B', fromBlocks_apply₂₂]
          rw [hE.2]
          simp [σ.injective.eq_iff, Matrix.one_apply]
      rw [h, det_fromBlocks_zero₁₂, det_one, mul_one]
      rfl
    have hQ : (Q.submatrix e σ).det ^ 2 = w693344 X.D ξ ^ 2 := w038422 Q e σ
    rw [h1, h2, det_mul, h3, det_mul, h4]
    linear_combination (N.det ^ 2 * w693344 (E ∘ B) τ ^ 2) * hQ

end w439130.V.w214750.w772755
