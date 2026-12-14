module
public import P.M44924

@[expose] public section

noncomputable section
namespace w387988.w430892.w628948
open MvPolynomial

private theorem w585398 {σ R : Type} [CommSemiring R] (s : σ) (P : MvPolynomial σ R) :
    (pderiv s P).totalDegree ≤ P.totalDegree - 1 := by
  classical
  refine Finset.sup_le fun e he => ?_
  have hmem : e + Finsupp.single s 1 ∈ P.support := by
    rw [mem_support_iff] at he ⊢
    intro h
    exact he (by rw [coeff_pderiv, h, zero_mul])
  have hle := le_totalDegree hmem
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
  omega

private theorem w722380 {σ R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (P : MvPolynomial σ R) (h : ∀ s, pderiv s P = 0) : P.totalDegree = 0 := by
  classical
  rw [totalDegree_eq_zero_iff]
  intro e he s
  by_contra hs
  have hle : Finsupp.single s 1 ≤ e := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hs)
  have hc : (pderiv s P).coeff (e - Finsupp.single s 1) = 0 := by simp [h s]
  rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
  have w713276 : (((e - Finsupp.single s 1 : σ →₀ ℕ) s : ℕ) + 1 : R) ≠ 0 := Nat.cast_add_one_ne_zero _
  exact (mem_support_iff.mp he) ((mul_eq_zero.mp hc).resolve_right w713276)

theorem w203524 {E F K : Type} [Field E] [CharZero E] [Field F] [Field K] [Algebra E F]
    [Algebra E K] (i : F →ₐ[E] K) {m : ℕ} (t : Fin m → K) (D : Fin m → Derivation E K K)
    (h0 : ∀ s a, D s (i a) = 0) (hδ : ∀ s s', D s (t s') = if s = s' then 1 else 0) :
    Function.Injective (eval₂Hom (i : F →+* K) t) := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
  have chain : ∀ s P, D s (eval₂ (i : F →+* K) t P) = eval₂ (i : F →+* K) t (pderiv s P) := by
    intro s P
    induction P using MvPolynomial.induction_on with
    | C a => simp [h0]
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp =>
      rw [eval₂_mul, Derivation.leibniz, hp, pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X, hδ,
        pderiv_X, Pi.single_apply]
      by_cases hsn : s = n
      · subst hsn; simp <;> ring
      · simp [hsn, Ne.symm hsn] <;> ring
  rw [injective_iff_map_eq_zero]
  intro P hP
  induction hd : P.totalDegree using Nat.strong_induction_on generalizing P with
  | _ d ih =>
    have hP' : eval₂ (i : F →+* K) t P = 0 := hP
    have w197245 : ∀ s, pderiv s P = 0 := by
      intro s
      by_contra w713276
      have hlt : (pderiv s P).totalDegree < d := by
        have h1 := w585398 s P
        rcases Nat.eq_zero_or_pos d with h | h
        · subst h
          have hC := totalDegree_eq_zero_iff_eq_C.mp hd
          exact absurd (by rw [hC, pderiv_C]) w713276
        · omega
      exact w713276 (ih _ hlt _ (by simpa [← chain, hP'] using (rfl : (0 : K) = 0)) rfl)
    have hC := totalDegree_eq_zero_iff_eq_C.mp (w722380 P w197245)
    rw [hC] at hP' ⊢
    rw [eval₂_C] at hP'
    rw [(i : F →+* K).injective (hP'.trans (map_zero _).symm), C_0]

end w387988.w430892.w628948
