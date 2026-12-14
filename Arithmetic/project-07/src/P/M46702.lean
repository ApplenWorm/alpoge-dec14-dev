module
public import P.M00797

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
namespace w300425
open MvPolynomial

variable {K : Type*} [Field K]

def w986759 (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

@[simp] theorem w062243 (i j : ℕ) : w986759 i j 0 = i := by simp [w986759]

@[simp] theorem w724846 (i j : ℕ) : w986759 i j 1 = j := by simp [w986759]

theorem w598006 (m : Fin 2 →₀ ℕ) : m = w986759 (m 0) (m 1) := by
  ext i; fin_cases i <;> simp

theorem w767983 (r : K) (n : ℕ) :
    C r * (X 0 * X 1 : MvPolynomial (Fin 2) K) ^ n = monomial (w986759 n n) r := by
  rw [mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial,
    mul_one, mul_one]
  rfl

theorem w620090 (x y z : K) :
    (C x * X 0 + C y * X 1 + C z : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp

theorem w311481 (α α' b b' : K) (G : MvPolynomial (Fin 2) K) :
    (w663756 α α' b b' G).totalDegree ≤ G.totalDegree := by
  apply w302445
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · have : (C (α' - α)⁻¹ * (C α' * (X 0 + C b) - C α * (X 1 + C b')) : MvPolynomial (Fin 2) K) =
        C ((α' - α)⁻¹ * α') * X 0 + C (-((α' - α)⁻¹ * α)) * X 1 +
          C ((α' - α)⁻¹ * (α' * b - α * b')) := by
      simp only [C_mul, C_neg, C_sub]; ring
    simp only [Matrix.cons_val_zero]
    rw [this]; exact w620090 _ _ _
  · have : (C (α' - α)⁻¹ * (X 0 + C b - (X 1 + C b')) : MvPolynomial (Fin 2) K) =
        C ((α' - α)⁻¹) * X 0 + C (-(α' - α)⁻¹) * X 1 + C ((α' - α)⁻¹ * (b - b')) := by
      simp only [C_mul, C_neg, C_sub]; ring
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [this]; exact w620090 _ _ _

theorem v537254 [CharZero K] (τ : K →+* K) (α α' : K) (hαα' : α ≠ α') (w740072 : τ α = α')
    (w632879 : ∀ x, τ (τ x) = x) (hfix : ∀ x, τ x = x → x ∈ Set.range (algebraMap ℚ K))
    (f : w260135) (k : ℕ) (hk : 2 ≤ k) (c : ℚ) (hc : c ≠ 0) (R : MvPolynomial (Fin 2) K)
    (hR : R.totalDegree < 2 * k)
    (hf : map (algebraMap ℚ K) f =
      C (algebraMap ℚ K c) * ((X 0 - C α * X 1) * (X 0 - C α' * X 1)) ^ k + R) :
    v820467 f ∨ ∃ (F : MvPolynomial (Fin 2) K) (b : K),
      map (algebraMap ℚ K) f = w739475 α α' b (τ b) F ∧
      (∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k)) ∧
      (∃ m ∈ F.support, m 0 = k ∧ m 1 = k) ∧ ∃ m ∈ F.support, m 0 < m 1 := by
  set ι := algebraMap ℚ K with hι
  have hc' : ι c ≠ 0 := by simpa [hι] using hc
  have w532320 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have w562702 : τ α' = α := by rw [← w740072, w632879]
  set w669257 := w663756 α α' 0 0 R with w918735
  have w221876 : w669257.totalDegree < 2 * k := (w311481 _ _ _ _ R).trans_lt hR
  set w042989 := monomial (w986759 k k) (ι c) + w669257 with w009718
  have hF0 : w739475 α α' 0 0 w042989 = map ι f := by
    rw [w009718, map_add, w918735, w827537 hαα', hf, ← w767983]
    simp [w739475]
  have w260889 : w042989.totalDegree ≤ 2 * k := by
    refine (totalDegree_add _ _).trans (max_le ?_ w221876.le)
    rw [totalDegree_monomial _ hc']
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two, w062243, w724846]
    omega
  set ρ := w669257.coeff (w986759 (k - 1) k) with hρ
  set b : K := -ρ / (ι c * k) with hb
  set F := shift b (τ b) w042989 with w517647
  have hF : map ι f = w739475 α α' b (τ b) F := by rw [w517647, w940564, hF0]
  have w776516 : ∀ m : Fin 2 →₀ ℕ, 2 * k ≤ m 0 + m 1 →
      F.coeff m = if w986759 k k = m then ι c else 0 := by
    intro m hm
    rw [w517647, w459792 _ _ _ _ (w260889.trans hm), w009718,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
      coeff_eq_zero_of_totalDegree_lt (w221876.trans_le ?_), add_zero]
    change 2 * k ≤ m.degree
    rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  have w612022 : F.coeff (w986759 (k - 1) k) = 0 := by
    rw [w517647, w009718, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, w287248,
      w459792 _ _ _ _ (by simp only [w062243, w724846]; omega)]
    simp only [w062243, w724846, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
    rw [show k - (k - 1) = 1 by omega, pow_one,
      Nat.choose_symm_of_eq_add (by omega : k = (k - 1) + 1), Nat.choose_one_right, ← hρ, hb]
    field_simp
    ring
  have w194937 : map τ (map ι f) = map ι f := by
    have h : τ.comp ι = ι := RingHom.ext_rat _ _
    rw [map_map, h]
  have hsym : F = rename (Equiv.swap 0 1) (map τ F) := by
    apply (show Function.Injective (w739475 α α' b (τ b)) from
      fun p q hpq => by
        simpa [w507775 hαα'] using congrArg (w663756 α α' b (τ b)) hpq)
    have h := w223317 τ α α' b (τ b) F
    rw [w740072, w562702, w632879, ← hF, w194937] at h
    rw [w937318, ← hF, h]
  have hswap : ∀ m : Fin 2 →₀ ℕ,
      F.coeff (Finsupp.mapDomain (Equiv.swap 0 1) m) = τ (F.coeff m) := by
    intro m
    conv_lhs => rw [hsym]
    rw [coeff_rename_mapDomain _ (Equiv.injective _), coeff_map]
  have w177693 : ∀ m : Fin 2 →₀ ℕ, Finsupp.mapDomain (Equiv.swap 0 1) m 0 = m 1 := by
    intro m
    simp
  have w197664 : ∀ m : Fin 2 →₀ ℕ, Finsupp.mapDomain (Equiv.swap 0 1) m 1 = m 0 := by
    intro m
    simp
  have w058584 : F.coeff (w986759 k k) = ι c := by
    rw [w776516 _ (by simp only [w062243, w724846]; omega)]
    simp
  by_cases hlt : ∃ m ∈ F.support, m 0 < m 1
  · refine Or.inr ⟨F, b, hF, fun m hm => ⟨?_, ?_⟩, ⟨w986759 k k, ?_, by simp⟩, hlt⟩
    · by_contra hcon
      push Not at hcon
      have w713276 : w986759 k k ≠ m := fun h => by
        have := hcon.2; rw [← h] at this; simp at this
      rw [mem_support_iff, w776516 m hcon.1] at hm
      simp [w713276] at hm
    · rintro ⟨h0, h1⟩
      rw [mem_support_iff, w598006 m, h1, show m 0 = k - 1 by omega, w612022] at hm
      exact hm rfl
    · rw [mem_support_iff, w058584]; exact hc'
  · left
    push Not at hlt
    have hdiag : ∀ m ∈ F.support, m 0 = m 1 := by
      intro m hm
      refine le_antisymm (not_lt.mp fun h => ?_) (hlt m hm)
      have hm' : Finsupp.mapDomain (Equiv.swap 0 1) m ∈ F.support := by
        rw [mem_support_iff, hswap]
        exact (map_ne_zero τ).mpr (mem_support_iff.mp hm)
      have := hlt _ hm'
      rw [w177693, w197664] at this
      omega
    have w669998 : ∀ m ∈ F.support, τ (F.coeff m) = F.coeff m := by
      intro m hm
      rw [← hswap]
      congr 1
      ext i
      fin_cases i
      · simp [w177693, hdiag m hm]
      · simp [w197664, hdiag m hm]
    set w642604 : Polynomial K := ∑ m ∈ F.support, Polynomial.monomial (m 0) (F.coeff m) with hPK
    have w661492 : Polynomial.aeval (X 0 * X 1 : MvPolynomial (Fin 2) K) w642604 = F := by
      rw [hPK, map_sum]
      conv_rhs => rw [← F.support_sum_monomial_coeff]
      refine Finset.sum_congr rfl fun m hm => ?_
      have e : w986759 (m 0) (m 0) = m := by
        ext i; fin_cases i <;> simp [hdiag m hm]
      rw [Polynomial.aeval_monomial, algebraMap_eq, w767983, e]
    have w724505 : ∀ n, τ (w642604.coeff n) = w642604.coeff n := by
      intro n
      rw [hPK, Polynomial.finsetSum_coeff, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Polynomial.coeff_monomial]
      split_ifs <;> simp [w669998 m hm]
    obtain ⟨P, hP⟩ : ∃ P : Polynomial ℚ, P.map ι = w642604 := by
      rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
      exact fun n => hfix _ (w724505 n)
    have w248363 : w642604.coeff k = ι c := by
      rw [hPK, Polynomial.finsetSum_coeff, Finset.sum_eq_single (w986759 k k)]
      · simp [w058584]
      · intro m hm w713276
        rw [Polynomial.coeff_monomial]
        split_ifs with h
        · exact absurd (by ext i; fin_cases i <;> simp [← h, hdiag m hm]) w713276
        · rfl
      · intro h
        exact absurd (mem_support_iff.mpr (by rw [w058584]; exact hc')) h
    have hPdeg : 2 ≤ P.natDegree := by
      refine hk.trans (Polynomial.le_natDegree_of_ne_zero fun h0 => hc' ?_)
      rw [← w248363, ← hP, Polynomial.coeff_map, h0, map_zero]
    set st := w739475 α α' b (τ b) (X 0 * X 1) with hst
    have w253574 : map τ st = st := by
      rw [hst, w223317, w740072, w562702, w632879]
      simp only [w739475, map_mul, map_X, aeval_X]
      simp [mul_comm]
    obtain ⟨Q, hQ⟩ : st ∈ Set.range (map ι) := by
      rw [mem_range_map_iff_coeffs_subset]
      intro x hx
      obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hx
      exact hfix _ (by rw [← coeff_map, w253574])
    refine Or.inl ⟨P, Q, hPdeg, map_injective ι ι.injective ?_⟩
    rw [hF, ← w661492, ← Polynomial.aeval_algHom_apply, ← hst, ← hQ, ← hP]
    exact (Polynomial.map_aeval_eq_aeval_map (RingHom.ext_rat _ _) P Q).symm

end w300425
end w439130.v648205.w626428
