module

public import Mathlib

@[expose] public section

namespace w357961
open Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

theorem w976084 [Fintype κ] {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    ∃ (s : Matrix ι κ ℤ) (q : ℤ), q ≠ 0 ∧ s * t = q • (1 : Matrix ι ι ℤ) := by
  refine ⟨(tᵀ * t).adjugate * tᵀ, (tᵀ * t).det, fun h => ?_, by rw [Matrix.mul_assoc, adjugate_mul]⟩
  obtain ⟨v, w573381, h0⟩ := exists_mulVec_eq_zero_iff.2 h
  refine w573381 (ht ?_)
  rw [mulVec_zero, ← dotProduct_self_eq_zero, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h0,
    zero_dotProduct]

theorem w483184 (P : Matrix ι ι ℤ → Prop) (one : P 1)
    (diag : ∀ i q, q ≠ 0 → P (diagonal (Function.update 1 i q)))
    (trans : ∀ i j c, i ≠ j → P (transvection i j c))
    (mul : ∀ a b, a.det ≠ 0 → b.det ≠ 0 → P a → P b → P (a * b))
    (cancel : ∀ (c : ℤ) a, c ≠ 0 → a.det ≠ 0 → P (c • 1) → P (c • a) → P a)
    {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : P p := by
  have hdiag : ∀ d : ι → ℤ, (∀ i, d i ≠ 0) → P (diagonal d) := fun d hd => by
    have : ∀ s : Finset ι, P (diagonal fun i => if i ∈ s then d i else 1) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using one
      | insert i s hi ih =>
        have := mul _ _ ?_ ?_ (diag i (d i) (hd i)) ih
        · rw [diagonal_mul_diagonal] at this
          convert this using 3 with k
          by_cases hk : k = i <;> simp [hk, hi]
        · simp [Finset.prod_update_of_mem, hd]
        · rw [det_diagonal]
          exact Finset.prod_ne_zero_iff.2 fun k _ => by split_ifs <;> simp [hd]
    simpa using this Finset.univ
  have w557112 : ∀ (a : Matrix ι ι ℤ) (c : ℤ) (m : Matrix ι ι ℚ), c ≠ 0 → m.det ≠ 0 →
      a.map (Int.castRingHom ℚ) = (c : ℚ) • m → a.det ≠ 0 := fun a c m hc hm e h => by
    have := (Int.castRingHom ℚ).map_det a
    rw [h, map_zero, RingHom.mapMatrix_apply, e, det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 hc)) hm this.symm
  have main := diagonal_transvection_induction_of_det_ne_zero
    (fun m : Matrix ι ι ℚ => ∃ (c : ℤ) (a : Matrix ι ι ℤ), c ≠ 0 ∧ a.map (Int.castRingHom ℚ) = (c : ℚ) • m ∧ P a)
    (p.map (Int.castRingHom ℚ)) (by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact Int.cast_ne_zero.2 hp) ?_ ?_ ?_
  · obtain ⟨c, a, hc, e, ha⟩ := main
    have : a = c • p := by
      ext i j
      have := congrFun (congrFun e i) j
      simp only [map_apply, Matrix.smul_apply, eq_intCast, smul_eq_mul] at this ⊢
      exact_mod_cast this
    exact cancel c p hc hp (by simpa [smul_one_eq_diagonal] using hdiag (fun _ => c) fun _ => hc) (this ▸ ha)
  · intro D hD
    obtain ⟨⟨c, hc⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) D
    choose d hd using hint
    have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
    refine ⟨c, diagonal d, hc0, ?_, hdiag d fun i h => ?_⟩
    · rw [diagonal_map (map_zero _), ← diagonal_smul]
      congr 1
      funext i
      simpa using hd i
    · have := hd i
      rw [det_diagonal, Finset.prod_ne_zero_iff] at hD
      simp [h, hc0, hD i] at this
  · rintro ⟨i, j, hij, x⟩
    have hb : (x.den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 x.den_nz
    have h₁ : ∀ k, Function.update (fun _ => (x.den : ℤ)) i 1 k ≠ 0 := fun k => by
      by_cases hk : k = i <;> simp [hk]
    have h₂ : (diagonal (Function.update (1 : ι → ℤ) i x.den)).det ≠ 0 := by
      simp [Finset.prod_update_of_mem]
    have h₃ : (transvection i j x.num).det ≠ 0 := by simp [det_transvection_of_ne i j hij]
    refine ⟨x.den, _, hb, ?_, mul _ _ (by simpa [Finset.prod_ne_zero_iff] using h₁)
      (by rw [det_mul]; exact mul_ne_zero h₃ h₂)
      (hdiag _ h₁) (mul _ _ h₃ h₂ (trans i j x.num hij) (diag i x.den hb))⟩
    ext k l
    simp only [TransvectionStruct.toMatrix, transvection, map_apply, diagonal_mul, mul_diagonal, Matrix.add_apply,
      one_apply, single_apply, Matrix.smul_apply, Function.update_apply, eq_intCast, smul_eq_mul, Pi.one_apply]
    by_cases hk : k = i <;> by_cases hl : l = i <;> by_cases hl' : l = j <;>
      simp [hk, hl, hl', hij, hij.symm, @eq_comm _ i, @eq_comm _ j, mul_comm, Rat.mul_den_eq_num]
  · rintro m m' hm hm' ⟨c, a, hc, e, ha⟩ ⟨c', a', hc', e', ha'⟩
    refine ⟨c * c', a * a', mul_ne_zero hc hc', ?_, mul _ _ (w557112 a c m hc hm e) (w557112 a' c' m' hc' hm' e') ha ha'⟩
    rw [Matrix.map_mul, e, e', smul_mul_smul_comm, Int.cast_mul]

end w357961
