import P.M73269

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w464786

def o153732 (t : ℤ) : ℤ := 6 * t * (t + 1) * (3 * t - 1) * (t - 3)

theorem w187608 {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (t : Λ) :
    (v220501 t).map f = v220501 (f t) := by
  simp [v220501, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow]

theorem w661800 {Λ : Type} [CommRing Λ] (t : Λ) : (v220501 t).natDegree ≤ 6 := by
  unfold v220501
  compute_degree

theorem w307662 {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') {R : Λ} {G : Λ[X]}
    (h : w405588 R G) : w405588 (f R) (G.map f) := by
  unfold w405588 at *
  have := Ideal.mem_map_of_mem (Polynomial.mapRingHom f) h
  rw [Ideal.map_span, Set.image_pair] at this
  simpa [Polynomial.derivative_map] using this

theorem w174460 {Λ : Type} [CommRing Λ] {N : Λ} {G : Λ[X]} {a : ℕ} (h : w405588 (N ^ a) G)
    (b : ℕ) : w405588 (N ^ (a + b)) G := by
  unfold w405588 at *
  rw [pow_add, C_mul]
  exact Ideal.mul_mem_right _ _ h

theorem w485620 (rev : v529054) (w570589 : v717320) (w031574 : w272473) :
    ∃ e : ℕ, ∀ t : ℤ, w405588 (o153732 t ^ e) (v220501 t) ∧ w405588 (o153732 t ^ e) (reflect 6 (v220501 t)) := by
  set N : ℤ[X] := 6 * X * (X + 1) * (3 * X - 1) * (X - 3) with hN
  have w926297 : ∀ (κ : Type) [Field κ] (ρ : ℤ[X] →+* κ), ρ N ≠ 0 →
      v407544 2 ((v220501 (X : ℤ[X])).map ρ) := by
    intro κ _ ρ hρ
    rw [w187608]
    have w821099 : ρ N = 6 * (ρ X * (ρ X + 1) * (3 * ρ X - 1) * (ρ X - 3)) := by
      simp only [hN, map_mul, map_add, map_sub, map_ofNat, map_one]
      ring
    rw [w821099] at hρ
    exact (w031574 κ (ρ X) (left_ne_zero_of_mul hρ)).1 (right_ne_zero_of_mul hρ)
  obtain ⟨e₁, h₁⟩ := w570589 ℤ[X] (v220501 X) N fun κ _ ρ h => (w926297 κ ρ h).2.1
  obtain ⟨e₂, h₂⟩ := w570589 ℤ[X] (reflect 6 (v220501 X)) N fun κ _ ρ h => by
    rw [← reflect_map]
    exact (rev κ κ 2 _ (w926297 κ ρ h)).1
  refine ⟨e₁ + e₂, fun t => ?_⟩
  have hφ : Polynomial.evalRingHom t N = o153732 t := by simp [hN, o153732]
  have hf : (v220501 (X : ℤ[X])).map (Polynomial.evalRingHom t) = v220501 t := by
    rw [w187608]; simp
  constructor
  · have := w307662 (Polynomial.evalRingHom t) (w174460 h₁ e₂)
    rwa [map_pow, hφ, hf] at this
  · have := w307662 (Polynomial.evalRingHom t) (add_comm e₂ e₁ ▸ w174460 h₂ e₁)
    rwa [map_pow, hφ, ← reflect_map, hf] at this

section valuation
variable {L : Type} [Field L] (O : ValuationSubring L)

theorem w141130 (m : ℤ) : O.valuation (m : L) ≤ 1 :=
  (O.valuation_le_one_iff _).2 (intCast_mem O m)

theorem w460605 {D : Derivation ℤ L L} {x y η η' : L} (h : w611105 O D x y η')
    (hle : O.valuation η ≤ O.valuation η') : w611105 O D x y η := by
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u, hu, hle.trans h⟩

theorem w608652 {D : Derivation ℤ L L} {x y η c : L} (hc : c ∈ O) (h : w611105 O D x y η) :
    w611105 O D x y (c * η) := by
  refine w460605 O h ?_
  rw [map_mul]
  exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hc)

theorem w259560 (D : Derivation ℤ L L) {a u : L} (ha : a ∈ O) (hu : u ∈ O) :
    O.valuation (a * D u) ≤ O.valuation (D u / u) := by
  by_cases h0 : u = 0
  · simp [h0]
  · have : a * D u = (a * u) * (D u / u) := by field_simp
    rw [this, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (mul_mem ha hu))

theorem w891267 (D : Derivation ℤ L L) {x y η a b u v : L} (ha : a ∈ O) (hb : b ∈ O)
    (hu : u ∈ O) (w573381 : v ∈ O) (huc : u ∈ Subfield.closure {x, y})
    (hvc : v ∈ Subfield.closure {x, y}) (h : η = a * D u + b * D v) : w611105 O D x y η := by
  rcases le_total (O.valuation (D u / u)) (O.valuation (D v / v)) with h1 | h1
  · refine ⟨v, hvc, ?_⟩
    rw [h]
    exact (Valuation.map_add _ _ _).trans
      (max_le ((w259560 O D ha hu).trans h1) (w259560 O D hb w573381))
  · refine ⟨u, huc, ?_⟩
    rw [h]
    exact (Valuation.map_add _ _ _).trans
      (max_le (w259560 O D ha hu) ((w259560 O D hb w573381).trans h1))

theorem w057026 (w911673 : O.valuation (6 : L) < 1) (m : ℤ) {s : L} (hs : O.valuation s = 1) :
    O.valuation (6 * (m : L) + s) = 1 := by
  rw [Valuation.map_add_eq_of_lt_right _ ?_, hs]
  rw [hs, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (w141130 O m)) w911673

theorem w230030 (w911673 : O.valuation (6 : L) < 1) (t : ℤ) (ht : t % 12 = 1) (e : ℕ) (w : L) :
    O.valuation (((48 ^ e : ℕ) : L) * w) = O.valuation (algebraMap ℤ L (o153732 t ^ e) * w) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = 12 * k + 1 := ⟨t / 12, by omega⟩
  have hfac : o153732 (12 * k + 1) =
      48 * ((6 * (2 * k) + 1) * (6 * k + 1) * (6 * (3 * k) + 1) * (6 * k + -1)) := by
    unfold o153732; ring
  have w313712 : O.valuation (1 : L) = 1 := map_one _
  have w408316 : O.valuation (-1 : L) = 1 := by rw [Valuation.map_neg, map_one]
  rw [algebraMap_int_eq, eq_intCast, hfac]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
    Nat.cast_pow, Nat.cast_ofNat, map_mul, map_pow]
  rw [show (6 : L) * (2 * (k : L)) = 6 * ((2 * k : ℤ) : L) by push_cast; ring,
    show (6 : L) * (3 * (k : L)) = 6 * ((3 * k : ℤ) : L) by push_cast; ring,
    w057026 O w911673 _ w313712, w057026 O w911673 _ w313712, w057026 O w911673 _ w313712,
    w057026 O w911673 _ w408316]
  simp

end valuation

section residue
variable {L : Type} [Field L] (O : ValuationSubring L)

theorem w925634 (w : O) : O.valuation (w : L) = 1 ↔ IsLocalRing.residue O w ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit, O.valuation_eq_one_iff]

theorem v893886 (w : O) : O.valuation (w : L) < 1 ↔ IsLocalRing.residue O w = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff]

theorem w238433 (m : ℤ) :
    O.valuation (m : L) = 1 ↔ (m : IsLocalRing.ResidueField O) ≠ 0 := by
  have := w925634 O (m : O)
  simpa using this

theorem w442170 (m : ℤ) :
    O.valuation (m : L) < 1 ↔ (m : IsLocalRing.ResidueField O) = 0 := by
  have := v893886 O (m : O)
  simpa using this

theorem w458863 (P : ℤ[X]) (w : O) :
    O.valuation (aeval (w : L) P) = 1 ↔
      (P.map (Int.castRingHom (IsLocalRing.ResidueField O))).eval
        (IsLocalRing.residue O w) ≠ 0 := by
  have h1 : aeval (w : L) P = ((aeval w P : O) : L) := by
    have := Polynomial.aeval_algebraMap_apply L w P
    exact this
  have h2 : IsLocalRing.residue O (aeval w P) =
      (P.map (Int.castRingHom _)).eval (IsLocalRing.residue O w) := by
    rw [aeval_def, Polynomial.hom_eval₂, eval_map]
    congr 1
  rw [h1, w925634, h2]

end residue

theorem w774844 (res : w681072) {L : Type} [Field L] (D : Derivation ℤ L L)
    (O : ValuationSubring L) (e : ℕ) (t : ℤ) (x y : L) (ht : t % 12 = 1) (hy : y ≠ 0)
    (hxy : y ^ 2 = aeval x (v220501 t))
    (hk : w405588 (o153732 t ^ e) (v220501 t) ∧ w405588 (o153732 t ^ e) (reflect 6 (v220501 t)))
    (w911673 : O.valuation (6 : L) < 1) (p : ℤ[X]) (hp : p.natDegree + 1 ≤ 2) :
    w611105 O D x y (((48 ^ e : ℕ) : L) * (aeval x p / y * D x)) := by
  obtain ⟨a, ha, b, hb, u, hu, v, w573381, huc, hvc, heq⟩ :=
    res ℤ L L D O 2 (v220501 t) p (o153732 t ^ e) x y (fun c => by simp [intCast_mem])
      (w661800 t) hp hk.1 hk.2 hy hxy
  have w463900 : w611105 O D x y (algebraMap ℤ L (o153732 t ^ e) * (aeval x p / y * D x)) := by
    refine w891267 O D ha hb hu w573381 huc hvc ?_
    rw [← smul_eq_mul a, ← smul_eq_mul b, ← heq, smul_eq_mul]
    ring
  exact w460605 O w463900 (w230030 O w911673 t ht e _).le

theorem w737304 (w533946 : v617641) (w031574 : w272473) (w030417 : w498032) {L : Type} [Field L]
    (D : Derivation ℤ L L) (O : ValuationSubring L) (t : ℤ) (x y : L) (hy : y ≠ 0)
    (hxy : y ^ 2 = aeval x (v220501 t)) (w911673 : O.valuation (6 : L) = 1) {c : L} (hc : c ∈ O) :
    w611105 O D x y (c * x / y * D x) ∧
      (O.valuation (t : L) = 1 → w611105 O D x y (c / y * D x)) := by
  have h2 : O.valuation (2 : L) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)) ?_
    calc (1 : _) = O.valuation (6 : L) := w911673.symm
      _ = O.valuation (2 : L) * O.valuation (3 : L) := by rw [← map_mul]; norm_num
      _ ≤ O.valuation (2 : L) :=
        mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (ofNat_mem O 3))
  have w367055 : (6 : IsLocalRing.ResidueField O) ≠ 0 := by
    have := (w238433 O 6).1 (by exact_mod_cast w911673)
    exact_mod_cast this
  have w887369 : v220501 (t : IsLocalRing.ResidueField O) =
      (v220501 t).map (Int.castRingHom (IsLocalRing.ResidueField O)) := by
    rw [w187608]; simp
  obtain ⟨-, hroots, hinf⟩ := w031574 _ (t : IsLocalRing.ResidueField O) w367055
  by_cases hx : x ∈ O
  · by_cases w264725 : ∀ i ≤ 2, (derivative^[i] (v220501 (t : IsLocalRing.ResidueField O))).eval
        (IsLocalRing.residue O ⟨x, hx⟩) = 0
    · obtain ⟨w846707, hx0⟩ := hroots _ w264725
      have htv : O.valuation (t : L) < 1 := (w442170 O t).2 w846707
      have hxv : O.valuation x < 1 := (v893886 O ⟨x, hx⟩).2 hx0
      have hcusp := w030417 L D O t x y hy hxy w911673 htv hxv
      refine ⟨?_, fun h => absurd h htv.ne⟩
      rw [show c * x / y * D x = c * (x / y * D x) by ring]
      exact w608652 O hc hcusp
    · push Not at w264725
      obtain ⟨i, hi, w713276⟩ := w264725
      have hunit : O.valuation (aeval x (derivative^[i] (v220501 t))) = 1 := by
        rw [show x = ((⟨x, hx⟩ : O) : L) from rfl, w458863,
          ← iterate_derivative_map, ← w887369]
        exact w713276
      have w925635 := w533946 L D O (v220501 t) x y hx hy hxy h2 ⟨i, hi, hunit⟩
      refine ⟨?_, fun _ => ?_⟩
      · rw [show c * x / y * D x = (c * x) * (1 / y * D x) by ring]
        exact w608652 O (mul_mem hc hx) w925635
      · rw [show c / y * D x = c * (1 / y * D x) by ring]
        exact w608652 O hc w925635
  · have hx0 : x ≠ 0 := fun h => hx (h ▸ zero_mem O)
    have w512847 : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    have w013873 : O.valuation x⁻¹ < 1 := by
      refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 w512847) fun h => hx ?_
      rw [← O.valuation_le_one_iff, ← inv_inv x, map_inv₀, h, inv_one]
    have w019127 : IsLocalRing.residue O ⟨x⁻¹, w512847⟩ = 0 := (v893886 O ⟨x⁻¹, w512847⟩).1 w013873
    have hY : (y / x ^ 3) ^ 2 = aeval x⁻¹ (reflect 6 (v220501 t)) := by
      let := invertibleOfNonzero hx0
      have := eval₂_reflect_mul_pow (algebraMap ℤ L) x 6 (v220501 t) (w661800 t)
      rw [invOf_eq_inv, ← aeval_def, ← aeval_def, ← hxy] at this
      rw [div_pow, ← this, ← pow_mul]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ hx0)
    obtain ⟨i, hi, w713276⟩ := hinf
    have hunit : O.valuation (aeval x⁻¹ (derivative^[i] (reflect 6 (v220501 t)))) = 1 := by
      rw [show x⁻¹ = ((⟨x⁻¹, w512847⟩ : O) : L) from rfl, w458863, w019127,
        ← iterate_derivative_map, ← reflect_map, ← w887369]
      exact w713276
    have w569949 : y / x ^ 3 ≠ 0 := div_ne_zero hy (pow_ne_zero _ hx0)
    obtain ⟨u, hu, hle⟩ :=
      w533946 L D O (reflect 6 (v220501 t)) x⁻¹ (y / x ^ 3) w512847 w569949 hY h2 ⟨i, hi, hunit⟩
    have w005232 : Subfield.closure {x⁻¹, y / x ^ 3} ≤ Subfield.closure {x, y} := by
      rw [Subfield.closure_le]
      rintro z (rfl | rfl)
      · exact inv_mem (Subfield.subset_closure (by simp))
      · exact div_mem (Subfield.subset_closure (by simp))
          (pow_mem (Subfield.subset_closure (by simp)) _)
    have w365541 : 1 / (y / x ^ 3) * D x⁻¹ = -(x / y * D x) := by
      rw [Derivation.leibniz_inv, smul_eq_mul]
      field_simp
    have w463900 : w611105 O D x y (x / y * D x) :=
      ⟨u, w005232 hu, by rw [← Valuation.map_neg, ← w365541]; exact hle⟩
    refine ⟨?_, fun _ => ?_⟩
    · rw [show c * x / y * D x = c * (x / y * D x) by ring]
      exact w608652 O hc w463900
    · rw [show c / y * D x = (c * x⁻¹) * (x / y * D x) by field_simp]
      exact w608652 O (mul_mem hc w512847) w463900

end w464786

theorem w464786 : w623374 := by
  intro rev w570589 res w533946 w031574 w030417
  obtain ⟨e, hk⟩ := w464786.w485620 rev w570589 w031574
  refine ⟨48 ^ e, by positivity, fun t L _ D O x y ht hy hxy => ?_⟩
  have hR : ((48 ^ e : ℕ) : L) ∈ O := natCast_mem O _
  by_cases w911673 : O.valuation (6 : L) < 1
  · refine ⟨?_, fun _ => ?_⟩
    · have := w464786.w774844 res D O e t x y ht hy hxy (hk t) w911673 X (by simp)
      rw [aeval_X] at this
      rw [show ((48 ^ e : ℕ) : L) * x / y * D x = ((48 ^ e : ℕ) : L) * (x / y * D x) by ring]
      exact this
    · have := w464786.w774844 res D O e t x y ht hy hxy (hk t) w911673 1 (by simp)
      rw [map_one] at this
      rw [show ((48 ^ e : ℕ) : L) / y * D x = ((48 ^ e : ℕ) : L) * (1 / y * D x) by ring]
      exact this
  · have w458281 : O.valuation (6 : L) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).2 (ofNat_mem O 6)) (not_lt.1 w911673)
    exact w464786.w737304 w533946 w031574 w030417 D O t x y hy hxy w458281 hR

end w439130.w705092.w113691
