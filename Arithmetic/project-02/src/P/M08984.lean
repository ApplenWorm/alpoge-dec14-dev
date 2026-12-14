import P.M80082

noncomputable section
namespace w439130.Flat.v033979
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w906888
open w357961.w080701 (w702044)

namespace w838412

section w738162
variable {K : Type} [Field K]

lemma w607318 {σ : Type} {m n : ℕ} {g q : MvPolynomial σ K} (hg : g.IsHomogeneous m) (hg0 : g ≠ 0)
    (h : (g * q).IsHomogeneous (m + n)) : q.IsHomogeneous n := by
  have key : ∀ k, homogeneousComponent (m + k) (g * q) = g * homogeneousComponent k q := by
    intro k
    conv_lhs => rw [← sum_homogeneousComponent q]
    rw [Finset.mul_sum, map_sum]
    have w220495 : ∀ j ∈ Finset.range (q.totalDegree + 1),
        homogeneousComponent (m + k) (g * homogeneousComponent j q) =
          if k = j then g * homogeneousComponent k q else 0 := by
      intro j _
      rw [homogeneousComponent_of_mem (hg.mul (homogeneousComponent_isHomogeneous j q))]
      by_cases hjk : k = j
      · subst hjk; simp
      · rw [if_neg (by omega), if_neg hjk]
    rw [Finset.sum_congr rfl w220495, Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rw [homogeneousComponent_eq_zero k q (by simp at hk; omega), mul_zero]
  intro d hd
  have w795580 : d.degree = (Finsupp.weight 1) d := by rw [Finsupp.degree_eq_weight_one]; rfl
  rw [← w795580]
  by_contra w713276
  have h1 : homogeneousComponent d.degree q = 0 := by
    have h0 : g * homogeneousComponent d.degree q = 0 := by
      rw [← key, homogeneousComponent_of_mem h, if_neg (by omega)]
    exact (mul_eq_zero.mp h0).resolve_left hg0
  have h2 := congrArg (fun P => P.coeff d) h1
  simp only [MvPolynomial.coeff_homogeneousComponent, if_pos rfl] at h2
  exact hd (by simpa using h2)

lemma w910860 {n : ℕ} {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous n)
    {g : Fin 2 → MvPolynomial (Fin 2) K} (hg : ∀ i, (g i).IsHomogeneous 1) : (bind₁ g P).IsHomogeneous n := by
  have h := hP.aeval g hg
  rw [one_mul] at h
  exact h

lemma w037894 : ∀ i, (![X 1, X 0] i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
  intro i; fin_cases i
  · exact isHomogeneous_X K 1
  · exact isHomogeneous_X K 0

lemma w740934 : ∀ i, (![X 1, X 0 - X 1] i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
  intro i; fin_cases i
  · exact isHomogeneous_X K 1
  · exact (isHomogeneous_X K 0).sub (isHomogeneous_X K 1)

variable {S : Type} [CommRing S] [Algebra K S]

lemma w419182 (x y : S) (P : MvPolynomial (Fin 2) K) : aeval ![x, y] (bind₁ ![X 1, X 0] P) = aeval ![y, x] P := by
  have hf : (fun i => aeval ![x, y] (![X 1, X 0] i : MvPolynomial (Fin 2) K)) = ![y, x] := by
    funext i; fin_cases i <;> simp
  rw [aeval_bind₁, hf]

lemma w912780 (x y : S) (P : MvPolynomial (Fin 2) K) :
    aeval ![x, y] (bind₁ ![X 1, X 0 - X 1] P) = aeval ![y, x - y] P := by
  have hf : (fun i => aeval ![x, y] (![X 1, X 0 - X 1] i : MvPolynomial (Fin 2) K)) = ![y, x - y] := by
    funext i; fin_cases i <;> simp
  rw [aeval_bind₁, hf]

end w738162

end w838412

open w838412 in
theorem w473868 : w265599 := by
  intro hSC w368621 p _ hp
  obtain ⟨w873329, w947525⟩ := hSC p hp
  obtain ⟨B, A, c, hc, hBA, w557112⟩ := w368621 p hp
  choose Q hQ using fun i => (hBA i).2
  have w613992 : (X 0 + X 1 : MvPolynomial (Fin 2) (w702044 p)) ^ p = X 0 ^ p + X 1 ^ p := add_pow_char _ _ _
  refine ⟨fun i => ![B i, -bind₁ ![X 1, X 0] (B i), -bind₁ ![X 1, X 0 - X 1] (B i)],
    fun i => ![A i, bind₁ ![X 1, X 0] (A i), bind₁ ![X 1, X 0 - X 1] (Q i)], ?_, ?_, ?_⟩
  · intro i v
    obtain ⟨δ, hB, hA, h1, h2⟩ := (hBA i).1
    have hsum : (X 0 + X 1 : MvPolynomial (Fin 2) (w702044 p)).IsHomogeneous 1 :=
      (isHomogeneous_X _ 0).add (isHomogeneous_X _ 1)
    have hg : ((X 0 + X 1 : MvPolynomial (Fin 2) (w702044 p)) ^ p).IsHomogeneous p := by
      have h := hsum.pow p
      rwa [one_mul] at h
    have hg0 : (X 0 + X 1 : MvPolynomial (Fin 2) (w702044 p)) ^ p ≠ 0 := by
      apply pow_ne_zero
      intro h
      have h' := congrArg (eval ![1, 0]) h
      simp at h'
    have w261472 : (Q i).IsHomogeneous δ := by
      refine w607318 hg hg0 ?_
      rw [← hQ i]
      have h3 := (isHomogeneous_X_pow (R := w702044 p) (1 : Fin 2) p).mul hA
      have h4 := hB.mul w873329
      rw [add_comm δ p] at h4
      exact h3.sub h4
    fin_cases v
    · exact ⟨δ, hB, hA, h1, h2⟩
    · exact ⟨δ, (w910860 hB w037894).neg, w910860 hA w037894, h1, h2⟩
    · exact ⟨δ, (w910860 hB w740934).neg, w910860 w261472 w740934, h1, h2⟩
  · intro S _ _ a b i v
    fin_cases v
    · rfl
    · change v449027 (-bind₁ ![X 1, X 0] (B i)) (bind₁ ![X 1, X 0] (A i)) b a = v449027 (B i) (A i) a b
      simp only [v449027, w616948, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, w419182]
      ring
    · change v449027 (-bind₁ ![X 1, X 0 - X 1] (B i)) (bind₁ ![X 1, X 0 - X 1] (Q i)) (a + b) a =
        v449027 (B i) (A i) a b
      have w081924 := ((w947525 S a b).1)
      have hF : (a.coeff 0 + b.coeff 0) ^ p = a.coeff 0 ^ p + b.coeff 0 ^ p := by
        have h := congrArg (aeval ![a.coeff 0, b.coeff 0]) w613992
        simpa using h
      have w715335 := congrArg (aeval ![a.coeff 0, b.coeff 0]) (hQ i)
      simp only [map_sub, map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons] at w715335
      simp only [v449027, w616948, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, w912780,
        WittVector.add_coeff_zero, add_sub_cancel_left, w081924]
      linear_combination (-(aeval ![a.coeff 0, b.coeff 0] (B i)) * a.coeff 1) * hF - a.coeff 0 ^ p * w715335
  · intro a b hu
    by_contra w713276
    push_neg at w713276
    have ha : IsUnit a := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu)
    have hb : IsUnit b := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)
    have hab : IsUnit (a + b) := isUnit_of_mul_isUnit_right hu
    have ha0 : a.coeff 0 ≠ 0 := (ha.map (WittVector.constantCoeff (p := p) (R := w702044 p))).ne_zero
    have w055743 : b.coeff 0 ≠ 0 := (hb.map (WittVector.constantCoeff (p := p) (R := w702044 p))).ne_zero
    have w110892 : a.coeff 0 + b.coeff 0 ≠ 0 := by
      have h := (hab.map (WittVector.constantCoeff (p := p) (R := w702044 p))).ne_zero
      rwa [WittVector.constantCoeff_apply, WittVector.add_coeff_zero] at h
    have e0 := w713276 0
    have e1 := w713276 1
    simp only [v449027, Matrix.cons_val_zero] at e0 e1
    have w672845 := congrArg (aeval ![a.coeff 0, b.coeff 0]) w557112
    simp only [map_sub, map_mul, map_pow, map_add, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Algebra.algebraMap_self, RingHom.id_apply] at w672845
    have hz : a.coeff 0 ^ p * b.coeff 0 ^ p * c * (a.coeff 0 + b.coeff 0) ^ p = 0 := by
      linear_combination (aeval ![a.coeff 0, b.coeff 0] (B 1)) * e0 - (aeval ![a.coeff 0, b.coeff 0] (B 0)) * e1 -
        (a.coeff 0 ^ p * b.coeff 0 ^ p) * w672845
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ w055743)) hc) (pow_ne_zero _ w110892) hz

end w439130.Flat.v033979
