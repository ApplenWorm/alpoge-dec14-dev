module
public import P.M66912

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField

variable {F : Type} [Field F] [NumberField F]

private lemma w848680 (v : HeightOneSpectrum (𝓞 F)) (m : ℤ) :
    v.valuation F (m : F) ≤ 1 := by
  have h := v.valuation_le_one (K := F) (m : 𝓞 F)
  exact_mod_cast h

private lemma w770198 (v : HeightOneSpectrum (𝓞 F)) (c : ℕ → ℤ) (N : ℕ)
    {a b : F} (ha : v.valuation F a ≤ 1) (hb : v.valuation F b ≤ 1) :
    v.valuation F (∑ i ∈ Finset.range N, (c i : F) * a ^ i -
      ∑ i ∈ Finset.range N, (c i : F) * b ^ i) ≤ v.valuation F (a - b) := by
  rw [← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  have hS : v.valuation F (∑ s ∈ Finset.range i, a ^ s * b ^ (i - 1 - s)) ≤ 1 :=
    Valuation.map_sum_le _ fun s _ => by
      rw [map_mul, map_pow, map_pow]
      exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)
  calc _ ≤ 1 * (1 * v.valuation F (a - b)) :=
        mul_le_mul' (w848680 v (c i)) (mul_le_mul' hS le_rfl)
    _ = v.valuation F (a - b) := by rw [one_mul, one_mul]

private lemma w312921 (v : HeightOneSpectrum (𝓞 F)) (m : ℤ) {x : F} {n : ℤ}
    (hx : v.valuation F x = WithZero.exp (-n)) (i : ℕ) :
    v.valuation F ((m : F) * x ^ i) ≤ WithZero.exp (-(n * i)) := by
  have hp : v.valuation F (x ^ i) = WithZero.exp (-(n * i)) := by
    rw [map_pow, hx, ← WithZero.exp_nsmul, nsmul_eq_mul]
    congr 1
    ring
  rw [map_mul, hp]
  calc _ ≤ 1 * WithZero.exp (-(n * i)) := mul_le_mul' (w848680 v m) le_rfl
    _ = _ := one_mul _

theorem w403473 (v : HeightOneSpectrum (𝓞 F)) {j : F} (hj : 0 < -w698702 v j)
    (c : ℕ → ℤ) (hc0 : c 0 = 1) (M : ℤ) :
    ∃ q : F, w698702 v q = -w698702 v j ∧ ∃ D₀ : ℕ, ∀ D, D₀ ≤ D →
      q * j - ∑ i ∈ Finset.range (D + 1), (c i : F) * q ^ i = 0 ∨
        M ≤ w698702 v (q * j - ∑ i ∈ Finset.range (D + 1), (c i : F) * q ^ i) := by
  classical
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp [w698702, WithZero.log_zero] at hj
  set n : ℤ := -w698702 v j with hn
  have w026434 : v.valuation F j = WithZero.exp n := by
    rw [← WithZero.exp_log ((Valuation.ne_zero_iff (v.valuation F)).2 hj0), hn, w698702, neg_neg]
  have w197992 : v.valuation F j⁻¹ = WithZero.exp (-n) := by
    rw [map_inv₀, w026434]
    exact (WithZero.exp_neg n).symm
  have hε : WithZero.exp (-n) ≤ 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  set K : ℕ := M.toNat with hK
  have w315479 : M ≤ (K : ℤ) := Int.self_le_toNat M
  let P : F → F := fun x => ∑ i ∈ Finset.range (K + 1), (c i : F) * x ^ i
  have step : ∀ k : ℕ, ∃ q : F, v.valuation F q = WithZero.exp (-n) ∧
      v.valuation F (q * j - P q) ≤ WithZero.exp (-(n * ((k : ℤ) + 1))) := by
    intro k
    induction k with
    | zero =>
      refine ⟨j⁻¹, w197992, ?_⟩
      have hP : j⁻¹ * j - P j⁻¹ = -∑ i ∈ Finset.range K, (c (i + 1) : F) * j⁻¹ ^ (i + 1) := by
        simp only [P]
        rw [Finset.sum_range_succ', hc0, inv_mul_cancel₀ hj0]
        push_cast
        ring
      rw [hP, Valuation.map_neg]
      refine Valuation.map_sum_le _ fun i _ => ?_
      refine (w312921 v _ w197992 _).trans (WithZero.exp_le_exp.2 ?_)
      push_cast
      nlinarith
    | succ k ih =>
      obtain ⟨q, hq, he⟩ := ih
      have hdiff : q - P q * j⁻¹ = (q * j - P q) * j⁻¹ := by
        rw [sub_mul, mul_assoc, mul_inv_cancel₀ hj0, mul_one]
      have hde : v.valuation F ((q * j - P q) * j⁻¹) ≤
          WithZero.exp (-(n * (((k + 1 : ℕ) : ℤ) + 1))) := by
        rw [map_mul, w197992]
        calc _ ≤ WithZero.exp (-(n * ((k : ℤ) + 1))) * WithZero.exp (-n) := mul_le_mul' he le_rfl
          _ = _ := by
            rw [← WithZero.exp_add]
            congr 1
            push_cast
            ring
      have hlt : v.valuation F ((q * j - P q) * j⁻¹) < v.valuation F q := by
        refine hde.trans_lt ?_
        rw [hq, WithZero.exp_lt_exp]
        push_cast
        nlinarith
      have hq' : v.valuation F (P q * j⁻¹) = WithZero.exp (-n) := by
        have h : P q * j⁻¹ = q - (q * j - P q) * j⁻¹ := by rw [← hdiff]; ring
        rw [h, Valuation.map_sub_eq_of_lt_left _ hlt, hq]
      refine ⟨P q * j⁻¹, hq', ?_⟩
      have h : P q * j⁻¹ * j - P (P q * j⁻¹) = P q - P (P q * j⁻¹) := by
        rw [mul_assoc, inv_mul_cancel₀ hj0, mul_one]
      rw [h]
      calc _ ≤ v.valuation F (q - P q * j⁻¹) :=
            w770198 v c (K + 1) (hq ▸ hε) (hq' ▸ hε)
        _ ≤ _ := by rw [hdiff]; exact hde
  obtain ⟨q, hq, he⟩ := step K
  refine ⟨q, ?_, K, fun D hD => ?_⟩
  · show -WithZero.log (v.valuation F q) = n
    rw [hq, WithZero.log_exp, neg_neg]
  have hsplit : q * j - ∑ i ∈ Finset.range (D + 1), (c i : F) * q ^ i =
      (q * j - P q) - ∑ i ∈ Finset.Ico (K + 1) (D + 1), (c i : F) * q ^ i := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : K + 1 ≤ D + 1)]
    ring
  have hbound : v.valuation F (q * j - ∑ i ∈ Finset.range (D + 1), (c i : F) * q ^ i) ≤
      WithZero.exp (-M) := by
    rw [hsplit]
    refine Valuation.map_sub_le _ (he.trans (WithZero.exp_le_exp.2 ?_))
      (Valuation.map_sum_le _ fun i hi => ?_)
    · nlinarith
    · refine (w312921 v _ hq _).trans (WithZero.exp_le_exp.2 ?_)
      have hi' : K + 1 ≤ i := (Finset.mem_Ico.1 hi).1
      have hi'' : (K : ℤ) + 1 ≤ i := by exact_mod_cast hi'
      nlinarith
  by_cases hx : q * j - ∑ i ∈ Finset.range (D + 1), (c i : F) * q ^ i = 0
  · exact Or.inl hx
  right
  rw [← WithZero.exp_log ((Valuation.ne_zero_iff (v.valuation F)).2 hx), WithZero.exp_le_exp] at hbound
  show M ≤ -WithZero.log _
  omega

end w387988
