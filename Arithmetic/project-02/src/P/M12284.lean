module
public import P.M03149

@[expose] public section

noncomputable section
namespace w439130.V.w564828.w501200.v265048
open v651840 Matrix

theorem w910200 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (f : ι → Derivation ℚ K K) (x : K) :
    (∑ i, f i) x = ∑ i, f i x := by
  have h := map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K)) f Finset.univ
  simp only [Derivation.coeFnAddMonoidHom_apply] at h
  rw [h, Finset.sum_apply]

theorem w333748 {K ι : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    (t : ι → K) (d : Derivation ℚ K K) (hκ : ∀ x ∈ κ, d x = 0) (ht : ∀ k, d (t k) = 0) {x : K}
    (hx : x ∈ w603589 κ t) : d x = 0 := by
  let F : IntermediateField ℚ K :=
    { carrier := {y | d y = 0}
      mul_mem' := fun {a c} ha hc => by
        simp only [Set.mem_setOf_eq] at ha hc ⊢
        rw [Derivation.leibniz, ha, hc, smul_zero, smul_zero, add_zero]
      one_mem' := Derivation.map_one_eq_zero d
      add_mem' := fun {a c} ha hc => by
        simp only [Set.mem_setOf_eq] at ha hc ⊢
        rw [map_add, ha, hc, add_zero]
      zero_mem' := map_zero d
      algebraMap_mem' := fun q => Derivation.map_algebraMap d q
      inv_mem' := fun a ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        rw [Derivation.leibniz_inv, ha, smul_zero] }
  have hle : w603589 κ t ≤ F :=
    sup_le (fun y hy => hκ y hy) (IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨k, rfl⟩; exact ht k))
  exact hle hx

theorem w038422 {m n R : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (p q : m ≃ n) : (A.submatrix p q).det ^ 2 = A.det ^ 2 := by
  have h : A.submatrix p q = (A.submatrix p p).submatrix id (p.trans q.symm).symm := by
    ext i j; simp
  rw [h, det_permute', det_submatrix_equiv_self, mul_pow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (p.trans q.symm).symm) with h1 | h1 <;> rw [h1] <;> simp

end w439130.V.w564828.w501200.v265048

namespace w439130.V.w564828.w501200
open v651840 Matrix v265048

theorem w686129 : w203980 := by
  intro w354342 𝒮 X b r t D v w751357 hD w573381 hvt
  classical
  have hXD : w850248.w101243 X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have w100907 : ∀ d : Derivation ℚ X.K X.K, (∀ x ∈ X.κ, d x = 0) → ∀ y, d y = ∑ j, d (X.T j) * X.D j y := by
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
  refine ⟨N.det, ?_, ?_⟩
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
      refine Fintype.linearIndependent_iff.mp w573381.2 (fun m => y (Sum.inr m)) ?_
      ext x
      have h := hsum x
      rw [w910200]
      simpa [Fintype.sum_sum_type, w, hl] using h
    exact hy0 (funext fun c => by cases c with | inl a => exact hl a | inr m => exact hr m)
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
          (of fun a m => D a (ξ (B' m)) / ξ (B' m)) 0 (of fun m m' => v m (ξ (B' m')) / ξ (B' m')) := by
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
        · simp only [w274090, u, of_apply, Sum.elim_inr, Function.comp_apply, B', fromBlocks_apply₁₂, Matrix.zero_apply]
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

end w439130.V.w564828.w501200
