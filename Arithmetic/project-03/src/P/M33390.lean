module
public import P.M36517

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual.w366615
open MvPolynomial
open scoped NNReal

variable {F : Type} [Field F] [Algebra w687479 F]

theorem w805026 (s : w267866) (n : ℕ) : s.v n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (s.v.map_add _ _).trans (max_le ih (by simp))

theorem w193099 (s : w267866) (n : ℤ) : s.v n ≤ 1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [Int.cast_natCast]; exact w805026 s k
  · rw [Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact w805026 s k

theorem w779748 (s : w267866) {n : ℕ} (h : ¬ s.p ∣ n) : s.v n = 1 := by
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd s.prime).2 h)
  have h1 : (u : w687479) * s.p + (w : w687479) * n = 1 := by exact_mod_cast congrArg (Int.cast (R := w687479)) huw
  refine le_antisymm (w805026 s n) (not_lt.1 fun hlt => ?_)
  have w242314 : s.v ((u : w687479) * s.p + (w : w687479) * n) < 1 := by
    refine lt_of_le_of_lt (s.v.map_add _ _) (max_lt ?_ ?_) <;> rw [map_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (w193099 s u)) s.lt
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (w193099 s w)) hlt
  rw [h1, map_one] at w242314
  exact lt_irrefl _ w242314

theorem w936188 {g : ℕ} (D : Derivation w687479 F F) (T : Fin g → F) (j : Fin g)
    (hD : ∀ i, D (T i) = if i = j then 1 else 0) (P : MvPolynomial (Fin g) w687479) :
    D (aeval T P) = aeval T (pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, hD, Derivation.leibniz, pderiv_X]
    by_cases h : i = j
    · subst h; simp [Pi.single_apply, smul_eq_mul]
    · simp [h, Pi.single_apply, Ne.symm h, smul_eq_mul]

theorem w500248 (hR : w082085) (s : w267866) (v : Valuation F ℝ≥0) {g : ℕ} (T : Fin g → F)
    (hc : ∀ c, v (algebraMap w687479 F c) = s.v c) (hT : ∀ i, v (T i) ≤ 1)
    (w613992 : ∀ c, s.v c ≤ 1 → ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1)
    (D : Fin g → Derivation w687479 F F) (w432260 : ∀ i j, D j (T i) = if i = j then 1 else 0)
    (w866059 : ∀ j f, v f < 1 → v (D j f) < 1) (n : ℕ) :
    ∀ P : MvPolynomial (Fin g) w687479, P.totalDegree = n → (∀ m, s.v (P.coeff m) ≤ 1) →
      (∃ m, s.v (P.coeff m) = 1) → ¬ v (aeval T P) < 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hn hle hunit hlt
  have hpos : 0 < P.totalDegree := by
    rcases Nat.eq_zero_or_pos P.totalDegree with h0 | h0
    · exfalso
      rw [totalDegree_eq_zero_iff_eq_C] at h0
      obtain ⟨m, hm⟩ := hunit
      rw [h0, coeff_C] at hm
      split_ifs at hm with hm0
      · rw [h0, aeval_C, hc, hm] at hlt
        exact lt_irrefl _ hlt
      · simp at hm
    · exact h0
  have w157548 : ∀ m, s.v (P.coeff m) = 1 → ∀ j, s.p ∣ m j := by
    intro m hm j
    by_contra hnd
    have w242643 : m j ≠ 0 := fun h => hnd (h ▸ dvd_zero _)
    set m' : Fin g →₀ ℕ := m - Finsupp.single j 1 with w970148
    have hm' : m' + Finsupp.single j 1 = m := by
      ext i
      simp only [m', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    have w157805 : m' j + 1 = m j := by rw [← hm']; simp
    have w795580 : (pderiv j P).totalDegree < n := by
      refine (Finset.sup_lt_iff (hn ▸ hpos)).2 fun m'' w272399 => ?_
      have w713276 : P.coeff (m'' + Finsupp.single j 1) ≠ 0 := by
        intro h0
        apply mem_support_iff.1 w272399
        rw [coeff_pderiv, h0, zero_mul]
      have := le_totalDegree (mem_support_iff.2 w713276)
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, hn] at this
      omega
    refine ih _ w795580 (pderiv j P) rfl (fun m'' => ?_) ⟨m', ?_⟩ ?_
    · rw [coeff_pderiv, map_mul]
      exact mul_le_one' (hle _) (by exact_mod_cast w805026 s (m'' j + 1))
    · rw [coeff_pderiv, hm', map_mul, hm, one_mul]
      have : (m' j : w687479) + 1 = ((m j : ℕ) : w687479) := by rw [← w157805]; push_cast; ring
      rw [this]
      exact w779748 s hnd
    · rw [← w936188 (D j) T j (fun i => w432260 i j)]
      exact w866059 j _ hlt
  obtain ⟨Q, w227398, w154719, w382668, w997735⟩ := hR F s v g T P hc hT w613992 hle hunit w157548 hpos hlt
  exact ih Q.totalDegree (hn ▸ w382668) Q rfl w227398 w154719 w997735

theorem w924291 (s : w267866) (v : Valuation F ℝ≥0) {g : ℕ} (T : Fin g → F)
    (hc : ∀ c, v (algebraMap w687479 F c) = s.v c) (hT : ∀ i, v (T i) ≤ 1)
    (w036682 : ∀ P : MvPolynomial (Fin g) w687479, (∀ m, s.v (P.coeff m) ≤ 1) → (∃ m, s.v (P.coeff m) = 1) →
      ¬ v (aeval T P) < 1) : w549286 s.v v T := by
  intro P
  have w728137 : ∀ d : Fin g →₀ ℕ, v (d.prod fun i k => T i ^ k) ≤ 1 := fun d => by
    rw [Finsupp.prod, map_prod]
    exact Finset.prod_le_one' fun i _ => by rw [map_pow]; exact pow_le_one' (hT i) _
  apply le_antisymm
  · conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine v.map_sum_le fun d hd => ?_
    rw [aeval_monomial, map_mul, hc]
    calc s.v (P.coeff d) * v (d.prod fun i k => T i ^ k) ≤ s.v (P.coeff d) * 1 := mul_le_mul_of_nonneg_left (w728137 d) zero_le
      _ = s.v (P.coeff d) := mul_one _
      _ ≤ _ := Finset.le_sup (f := fun d => s.v (P.coeff d)) hd
  · rcases P.support.eq_empty_or_nonempty with he | w713276
    · rw [he, Finset.sup_empty]; exact zero_le
    obtain ⟨d0, w579870, hmax⟩ := Finset.exists_max_image P.support (fun d => s.v (P.coeff d)) w713276
    set a := P.coeff d0 with ha
    have ha0 : a ≠ 0 := mem_support_iff.1 w579870
    have hva : s.v a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
    refine Finset.sup_le fun d hd => (hmax d hd).trans ?_
    have hk := w036682 (C a⁻¹ * P) (fun m => ?_) ⟨d0, ?_⟩
    · rw [map_mul, aeval_C, map_mul, hc, map_inv₀, not_lt] at hk
      calc s.v a = s.v a * 1 := (mul_one _).symm
        _ ≤ s.v a * ((s.v a)⁻¹ * v (aeval T P)) := mul_le_mul_of_nonneg_left hk zero_le
        _ = v (aeval T P) := mul_inv_cancel_left₀ hva _
    · rw [coeff_C_mul, map_mul, map_inv₀]
      by_cases hm : m ∈ P.support
      · calc (s.v a)⁻¹ * s.v (P.coeff m) ≤ (s.v a)⁻¹ * s.v a := mul_le_mul_of_nonneg_left (hmax m hm) zero_le
          _ = 1 := inv_mul_cancel₀ hva
      · rw [notMem_support_iff.1 hm, map_zero, mul_zero]; exact zero_le
    · rw [coeff_C_mul, ← ha, inv_mul_cancel₀ ha0, map_one]

theorem w221606 (hD : w233637) (hR : w082085) : w887103 := by
  intro w768197 w095606 F _ _ s v g T w618899 hfr
  obtain ⟨D, w432260, -, w866059⟩ := hD F s v g T w768197 w618899 hfr
  exact w924291 s v T w618899.const hfr.mem fun P =>
    w500248 hR s v T w618899.const hfr.mem (w095606 s).2.1 D w432260 w866059 P.totalDegree P rfl

end w439130.w611278.Dual.w366615
