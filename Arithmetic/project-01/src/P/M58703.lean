module
public import P.M38405

noncomputable section
namespace w439130.w611278.Dual
namespace w665521
open scoped NNReal

variable {E F : Type} [Field E] [Field F] [Algebra E F] {g : ℕ} {T : Fin g → F}
  {u : Valuation E ℝ≥0} {v : Valuation F ℝ≥0}

theorem w118507 (h : w549286 u v T) (r : E) : v (algebraMap E F r) = u r := by
  classical
  have hr := h (MvPolynomial.C r)
  rw [MvPolynomial.aeval_C] at hr
  rw [hr]
  by_cases h0 : r = 0
  · simp [h0]
  · rw [MvPolynomial.C_apply, MvPolynomial.support_monomial, if_neg h0, Finset.sup_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

theorem w199197 (h : w549286 u v T) {P : MvPolynomial (Fin g) E} (hP : P ≠ 0) :
    ∃ d ∈ P.support, v (MvPolynomial.aeval T P) = u (P.coeff d) := by
  rw [h P]
  exact Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hP)) _

theorem w518987 (h : w549286 u v T) (P : MvPolynomial (Fin g) E) (d : Fin g →₀ ℕ) :
    u (P.coeff d) ≤ v (MvPolynomial.aeval T P) := by
  rw [h P]
  by_cases hd : d ∈ P.support
  · exact Finset.le_sup (f := fun d => u (P.coeff d)) hd
  · have hc : P.coeff d = 0 := by simpa using hd
    rw [hc, map_zero]
    exact zero_le

theorem w810105 (hT : IntermediateField.adjoin E (Set.range T) = ⊤) (x : F) :
    ∃ a b : MvPolynomial (Fin g) E, MvPolynomial.aeval T b ≠ 0 ∧
      x * MvPolynomial.aeval T b = MvPolynomial.aeval T a := by
  have hx : x ∈ IntermediateField.adjoin E (Set.range T) := by rw [hT]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 hr
  obtain ⟨b, rfl⟩ := (AlgHom.mem_range _).1 hs
  by_cases hb : MvPolynomial.aeval T b = 0
  · exact ⟨0, 1, by simp, by simp [hb]⟩
  · exact ⟨a, b, hb, div_mul_cancel₀ _ hb⟩

theorem w474459 (h : w549286 u v T) (hT : IntermediateField.adjoin E (Set.range T) = ⊤) (x : F)
    (hx : v x ≤ 1) : ∃ a b : MvPolynomial (Fin g) E, (∀ d, u (a.coeff d) ≤ 1 ∧ u (b.coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T b) = 1 ∧ x * MvPolynomial.aeval T b = MvPolynomial.aeval T a := by
  obtain ⟨a, b, hb, hab⟩ := w810105 hT x
  have w055743 : b ≠ 0 := by
    rintro rfl
    exact hb (map_zero _)
  obtain ⟨d₀, hd₀, hvb⟩ := w199197 h w055743
  have hc : b.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have huc : u (b.coeff d₀) ≠ 0 := (Valuation.ne_zero_iff u).2 hc
  refine ⟨MvPolynomial.C (b.coeff d₀)⁻¹ * a, MvPolynomial.C (b.coeff d₀)⁻¹ * b, fun d => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (w518987 h _ d).trans ?_
    rw [map_mul, MvPolynomial.aeval_C, ← hab, map_mul, map_mul, w118507 h, hvb, map_inv₀,
      mul_comm (v x), ← mul_assoc, inv_mul_cancel₀ huc, one_mul]
    exact hx
  · rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 huc), mul_one]
    exact (w518987 h b d).trans hvb.le
  · rw [map_mul, MvPolynomial.aeval_C, map_mul, w118507 h, hvb, map_inv₀, inv_mul_cancel₀ huc]
  · rw [map_mul, map_mul, MvPolynomial.aeval_C, ← hab]
    ring

def w632433 (T : Fin g → F) (K : Subfield E) : Subfield F where
  carrier := {y | ∃ P Q : MvPolynomial (Fin g) E, (∀ d, P.coeff d ∈ K) ∧ (∀ d, Q.coeff d ∈ K) ∧
    MvPolynomial.aeval T Q ≠ 0 ∧ y * MvPolynomial.aeval T Q = MvPolynomial.aeval T P}
  mul_mem' := by
    rintro y₁ y₂ ⟨P₁, Q₁, hP₁, hQ₁, h₁, e₁⟩ ⟨P₂, Q₂, hP₂, hQ₂, h₂, e₂⟩
    refine ⟨P₁ * P₂, Q₁ * Q₂, fun d => ?_, fun d => ?_, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
    · rw [MvPolynomial.coeff_mul]
      exact K.sum_mem fun i _ => K.mul_mem (hP₁ _) (hP₂ _)
    · rw [MvPolynomial.coeff_mul]
      exact K.sum_mem fun i _ => K.mul_mem (hQ₁ _) (hQ₂ _)
    · rw [map_mul, map_mul, ← e₁, ← e₂]
      ring
  one_mem' := ⟨1, 1, fun d => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp,
    fun d => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp, by simp, by simp⟩
  add_mem' := by
    rintro y₁ y₂ ⟨P₁, Q₁, hP₁, hQ₁, h₁, e₁⟩ ⟨P₂, Q₂, hP₂, hQ₂, h₂, e₂⟩
    refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, fun d => ?_, fun d => ?_, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      exact K.add_mem (K.sum_mem fun i _ => K.mul_mem (hP₁ _) (hQ₂ _))
        (K.sum_mem fun i _ => K.mul_mem (hP₂ _) (hQ₁ _))
    · rw [MvPolynomial.coeff_mul]
      exact K.sum_mem fun i _ => K.mul_mem (hQ₁ _) (hQ₂ _)
    · rw [map_add, map_mul, map_mul, map_mul, ← e₁, ← e₂]
      ring
  zero_mem' := ⟨0, 1, fun d => by simp, fun d => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp,
    by simp, by simp⟩
  neg_mem' := by
    rintro y ⟨P, Q, hP, hQ, h, e⟩
    refine ⟨-P, Q, fun d => ?_, hQ, h, ?_⟩
    · rw [MvPolynomial.coeff_neg]
      exact K.neg_mem (hP d)
    · rw [map_neg, ← e]
      ring
  inv_mem' := by
    rintro y ⟨P, Q, hP, hQ, h, e⟩
    by_cases hy : y = 0
    · refine ⟨0, 1, fun d => by simp, fun d => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp,
        by simp, by simp [hy]⟩
    · refine ⟨Q, P, hQ, hP, ?_, ?_⟩
      · rw [← e]
        exact mul_ne_zero hy h
      · rw [← e]
        field_simp

theorem w031488 (h : w549286 u v T) {K : Subfield E} {c : ℝ≥0}
    (hK : ∀ y ∈ K, y ≠ 0 → ∃ n : ℤ, u y = c ^ n) {P : MvPolynomial (Fin g) E} (hP : ∀ d, P.coeff d ∈ K)
    (h0 : MvPolynomial.aeval T P ≠ 0) : ∃ n : ℤ, v (MvPolynomial.aeval T P) = c ^ n := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact h0 (map_zero _)
  obtain ⟨d, hd, e⟩ := w199197 h hP0
  obtain ⟨n, hn⟩ := hK _ (hP d) (MvPolynomial.mem_support_iff.1 hd)
  exact ⟨n, e.trans hn⟩

variable [Algebra w687479 E] [Algebra w687479 F] [IsScalarTower w687479 E F]

theorem w540343 {s : w267866} (hu : w399005 s u) (h : w549286 u v T)
    (hT : IntermediateField.adjoin E (Set.range T) = ⊤) : w399005 s v where
  const c := by rw [IsScalarTower.algebraMap_apply w687479 E F, w118507 h, hu.const]
  level S := by
    classical
    choose a b hb hab using fun x : F => w810105 hT x
    obtain ⟨K, π, hC, hπ, w452736, w237831, hK⟩ := hu.level (S.biUnion fun x => (a x).coeffs ∪ (b x).coeffs)
    have hπ' : s.v π ≠ 0 := (Valuation.ne_zero_iff _).2 w452736
    refine ⟨w632433 T K, π, fun x hx => ?_, ?_, w452736, w237831, ?_⟩
    · refine ⟨a x, b x, fun d => ?_, fun d => ?_, hb x, hab x⟩
      · by_cases h0 : (a x).coeff d = 0
        · rw [h0]
          exact K.zero_mem
        · exact hC (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_union_left _ (MvPolynomial.coeff_mem_coeffs _ h0)⟩)
      · by_cases h0 : (b x).coeff d = 0
        · rw [h0]
          exact K.zero_mem
        · exact hC (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_union_right _ (MvPolynomial.coeff_mem_coeffs _ h0)⟩)
    · refine ⟨MvPolynomial.C (algebraMap w687479 E π), 1, fun d => ?_,
        fun d => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp, by simp, ?_⟩
      · rw [MvPolynomial.coeff_C]
        split_ifs
        · exact hπ
        · exact K.zero_mem
      · rw [map_one, mul_one, MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply w687479 E F]
    · rintro y ⟨P, Q, hP, hQ, w307765, e⟩ hy
      have hP0 : MvPolynomial.aeval T P ≠ 0 := by
        rw [← e]
        exact mul_ne_zero hy w307765
      obtain ⟨w716020, w683593⟩ := w031488 h hK hP hP0
      obtain ⟨w824767, w293824⟩ := w031488 h hK hQ w307765
      have e' : v y * s.v π ^ w824767 = s.v π ^ w716020 := by rw [← w293824, ← w683593, ← map_mul, e]
      refine ⟨w716020 - w824767, ?_⟩
      rw [zpow_sub₀ hπ', eq_div_iff (zpow_ne_zero _ hπ'), e']

end w665521

public theorem w188009 : w895562 := by
  unfold w895562 w665521 w539432
  intro E F _ _ _ _ _ _ g T s u v hu hT h
  exact ⟨w665521.w540343 hu h hT, fun x hx => w665521.w474459 h hT x hx⟩

end w439130.w611278.Dual
