import P.M86950
import P.M37424
import P.M07179
set_option autoImplicit false

namespace w858682.w882135
open MvPolynomial IntermediateField w955610 E291425 w740347 w456828
attribute [local irreducible] w456828.w731930
noncomputable section
variable {M κ δ k G : ℕ} {D : w886607 M κ δ} {L : Type} [Field L] [Algebra w687479 L] {x : Fin (M + 1) → L}

theorem top (ok : D.v364617 k G) (hx : w001567 w687479 x = D.I) : w901613.K.Top {P ∈ D.I | P.totalDegree ≤ k} x :=
  w901613.K.v013735.2 ⟨⟨RingHom.ker_isPrime _, Ideal.span_le.2 fun _ a => hx.ge a.1⟩, fun Q q _ => hx.le.trans (le_trans (by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := w687479)]
    exact fun P a y hy => ok.cut y (fun P a b => hy P (Ideal.subset_span ⟨a, b⟩)) a) (q.1.radical_le_iff.2 q.2))⟩
theorem w385314 (ok : D.v364617 k G) (hx : w001567 w687479 x = D.I) : ∃ l, x l ≠ 0 := by
  obtain ⟨p, ⟨p0, w584435, -⟩, -⟩ := ok.dense 1 ⟨(Ideal.ne_top_iff_one _).1 D.prime.1, 0, G.zero_le, isHomogeneous_one _ _⟩
  exact (Function.ne_iff.1 p0).imp fun l w702372 z => w702372 ((aeval_X (R := w687479) p l).symm.trans
    (w584435 (hx.le ((aeval_X (R := w687479) x l).trans z))))
theorem w888906 (ok : D.v364617 k G) (hx : w001567 w687479 x = D.I) (w504903 : w761908.Top w687479 x) : ∃ Δ : w387038 M w687479, Δ.totalDegree ≤ T 20 k ∧ aeval x Δ ≠ 0 ∧
    ∀ a, (∀ O : ValuationSubring L, Over w687479 O → ∃ j, O.valuation a ≤ O.valuation (x j)) → ∃ A : w387038 M w687479, aeval x Δ * a = aeval x A := by
  have l := ok.le
  have t2 := D.two
  obtain ⟨J, -, w630743, w367541⟩ := w901613.K.v059528 (k := w687479) x (J := ∅) algebraicIndependent_empty_type
  obtain ⟨c, c1, it⟩ := w901613.K.v191352.w476249 (Fin (M + 1)) J
  obtain ⟨c', c2, g2⟩ := w901613.K.v191352.w374933 (Fin (M + 1)) (Option J)
  obtain ⟨r, r1, r2, w080042, -⟩ := it k _ L x Subtype.val 1 (by omega) (fun _ a => a.2) (top ok hx) w367541
    (totalDegree_one.trans_le k.zero_le) (by simp)
  simp only [Fintype.card_fin] at c1 c2
  refine (v537254 w504903 Subtype.val w630743 w367541 r2 (fun O o d j => (O.valuation_le_one_iff _).1 ((w080042 j O o).trans (pow_le_one' (max_le le_rfl
    (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (d i))) _))) (d := k ^ c + k) (N := (k ^ c + k) ^ c') (by omega)
    fun q w914363 => g2 _ _ L x q (le_add_left (by omega)) (fun P a => a.2.trans (Nat.le_add_left _ _)) (top ok hx) w914363).imp
      fun Δ h => ⟨h.1.trans ?_, h.2⟩
  have hk : ∀ j, Le j (T 0 k) k := fun j => Le.v570375 (w433651 0 k)
  have hc : ∀ a ≤ 8 * k, Le 1 (T 0 k) a := fun a u => (Le.mul Le.v952775 (hk 0)).v558824 u
  have hd : Le 4 (T 0 k) (k ^ c + k) := ((hk 1).pow (hc c (by omega))).add (hk 3)
  exact w560616 8 0 (((hd.pow ((hc c' (by omega)).mono (k := 4))).mul (hd.mono (k := 6))).add (hd.mono (k := 7)))

theorem w768951 : w852311 := fun M κ δ D k G ok => by
  obtain ⟨L₁, _, _, _, x₁, h₁⟩ := w955610.D.v779970 D.prime
  have hx := w761908.w628611.trans h₁
  have w504903 := w761908.w432227 (k := w687479) (x := x₁)
  generalize w761908.up w687479 x₁ = x at hx w504903
  obtain ⟨l, xl⟩ := w385314 ok hx
  have x0 : x ≠ 0 := Function.ne_iff.2 ⟨l, xl⟩
  have hh : Hom (w001567 w687479 x) := hx.symm ▸ D.hom
  obtain ⟨Δ, d1, d0, h⟩ := w888906 ok hx w504903
  obtain ⟨e, e1, e0⟩ : ∃ e ∈ Finset.range (Δ.totalDegree + 1), aeval x (homogeneousComponent e Δ) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rwa [← map_sum, sum_homogeneousComponent])
  refine ⟨e, (Finset.mem_range_succ_iff.1 e1).trans d1, homogeneousComponent e Δ, fun m => e0 (hx.ge m),
    homogeneousComponent_isHomogeneous _ _, fun L _ _ y a hy m v => ?_⟩
  obtain ⟨ψ, hψ⟩ := w504903.w836074 (hy.trans hx.symm)
  obtain rfl : (fun i => ψ (x i)) = y := funext hψ
  obtain ⟨b, rfl⟩ : ∃ b, ψ b = a := let ⟨P, Q, u⟩ := (mem_adjoin_range_iff w687479 _ a).1 m
    ⟨aeval x P / aeval x Q, by rw [map_div₀, comp_aeval_apply x ψ, comp_aeval_apply x ψ, u]⟩
  have hb := w761908.w162255 (j := 1) ψ x0 fun O o => (v O o).trans_eq (pow_one _).symm
  obtain ⟨A, s⟩ := h b fun O o => (w761908.w708764 x0 hb O o).imp fun j t => t.trans_eq (congrArg _ (pow_one _))
  have := w761908.w522291 (x := x) (G := A) (H := Δ * X l) (β := b / x l)
    ((Set.finite_singleton (0 : w687479)).infinite_compl.image (algebraMap w687479 _).injective.injOn) (by
      rintro _ ⟨c, c0, rfl⟩
      obtain ⟨f, hf⟩ := w504903.v563462 hh c0
      have := congrArg f s
      rw [map_mul, comp_aeval_apply x f, comp_aeval_apply x f, funext hf, w504903.w218523 hh xl f ((map_ne_zero _).2 c0) hf hb] at this
      rw [← this, map_mul, aeval_X, pow_one, mul_left_comm (b / x l), mul_left_comm (b / x l), div_mul_cancel₀ _ xl])
  have ce : homogeneousComponent (e + 1) (Δ * X l) = homogeneousComponent e Δ * X l := by
    rw [← w231890, ← w231890, map_mul, w401423 (isHomogeneous_X _ l), ← mul_assoc, Polynomial.coeff_mul_X_pow,
      Polynomial.coeff_mul_C]
  refine ⟨homogeneousComponent (e + 1) A, homogeneousComponent_isHomogeneous _ _, ?_⟩
  rw [← comp_aeval_apply x ψ, ← comp_aeval_apply x ψ, ← map_mul, ← w761908.w156598 A, this, Polynomial.coeff_C_mul, w761908.w156598, ce,
    map_mul (aeval x), aeval_X, mul_left_comm, div_mul_cancel₀ _ xl]

end
end w858682.w882135
