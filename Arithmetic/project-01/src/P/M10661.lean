module
public import P.M02036

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494.w905897
open MvPolynomial
open scoped NNReal

variable {Φ : Type} [Field Φ]

private theorem w149892 (w : Valuation Φ ℝ≥0) {x : Φ} (hx : w x ≤ 1) :
    w915798 w x = IsLocalRing.residue w.valuationSubring ⟨x, (w.mem_valuationSubring_iff x).2 hx⟩ :=
  dif_pos hx

private theorem w688505 (w : Valuation Φ ℝ≥0) {x : Φ} (hx : w x ≤ 1) :
    w915798 w x = 0 ↔ w x < 1 := by
  rw [w149892 w hx, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one]

private theorem w254696 (w : Valuation Φ ℝ≥0) : w915798 w 0 = 0 :=
  (w688505 w (by simp)).2 (by simp)

private theorem w552920 (w : Valuation Φ ℝ≥0) : w915798 w 1 = 1 := by
  rw [w149892 w (by simp)]
  exact map_one _

private theorem w647733 (w : Valuation Φ ℝ≥0) {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w915798 w (x + y) = w915798 w x + w915798 w y := by
  rw [w149892 w ((w.map_add x y).trans (max_le hx hy)), w149892 w hx, w149892 w hy,
    ← map_add (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem w539692 (w : Valuation Φ ℝ≥0) {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w915798 w (x * y) = w915798 w x * w915798 w y := by
  rw [w149892 w ((map_mul w x y).trans_le (mul_le_one' hx hy)), w149892 w hx, w149892 w hy,
    ← map_mul (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem w152844 (w : Valuation Φ ℝ≥0) {x : Φ} (hx : w x ≤ 1) :
    w915798 w (-x) = -w915798 w x := by
  rw [w149892 w ((Valuation.map_neg w x).trans_le hx), w149892 w hx, ← map_neg (IsLocalRing.residue w.valuationSubring)]
  rfl

private def v044204 {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R → S) (Q : MvPolynomial σ R) :
    MvPolynomial σ S :=
  ∑ d ∈ Q.support, monomial d (f (Q.coeff d))

private theorem v007950 {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R → S) (hf : f 0 = 0)
    (Q : MvPolynomial σ R) (d : σ →₀ ℕ) : (v044204 f Q).coeff d = f (Q.coeff d) := by
  classical
  rw [v044204, coeff_sum]
  simp only [coeff_monomial]
  first | rw [Finset.sum_ite_eq'] | rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, hf]

private theorem w877722 {σ R A : Type} [CommRing R] [CommRing A] [Algebra R A] (x : σ → A)
    (P : MvPolynomial σ R) {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
    aeval x P = ∑ d ∈ s, algebraMap R A (P.coeff d) * ∏ i ∈ d.support, x i ^ d i := by
  rw [aeval_def, eval₂_eq]
  refine Finset.sum_subset hs fun d _ hd => ?_
  rw [notMem_support_iff.1 hd, map_zero, zero_mul]

variable (E : Type) [Field E] [Algebra E Φ]

private theorem w260605 (w : Valuation Φ ℝ≥0) (c : E) :
    w915798 w (algebraMap E Φ c) ∈ w741080 w (Set.range (algebraMap E Φ)) := by
  by_cases h : w (algebraMap E Φ c) ≤ 1
  · exact Subfield.subset_closure ⟨algebraMap E Φ c, ⟨⟨c, rfl⟩, h⟩, rfl⟩
  · rw [w915798, dif_neg h]
    exact zero_mem _

private def w547214 (w : Valuation Φ ℝ≥0) (c : E) : w741080 w (Set.range (algebraMap E Φ)) :=
  ⟨w915798 w (algebraMap E Φ c), w260605 E w c⟩

private theorem w263327 (w : Valuation Φ ℝ≥0) : w547214 E w 0 = 0 :=
  Subtype.ext (show w915798 w (algebraMap E Φ 0) = 0 by rw [map_zero, w254696])

private def w795327 (w : Valuation Φ ℝ≥0) : Subfield (IsLocalRing.ResidueField w.valuationSubring) where
  carrier := {q | ∃ e : E, w (algebraMap E Φ e) ≤ 1 ∧ w915798 w (algebraMap E Φ e) = q}
  mul_mem' := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
    exact ⟨e * f, by rw [map_mul, map_mul]; exact mul_le_one' he hf, by rw [map_mul, w539692 w he hf]⟩
  one_mem' := ⟨1, by simp, by rw [map_one, w552920]⟩
  add_mem' := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
    exact ⟨e + f, by rw [map_add]; exact (w.map_add _ _).trans (max_le he hf),
      by rw [map_add, w647733 w he hf]⟩
  zero_mem' := ⟨0, by simp, by rw [map_zero, w254696]⟩
  neg_mem' := by
    rintro _ ⟨e, he, rfl⟩
    exact ⟨-e, by rw [map_neg, Valuation.map_neg]; exact he, by rw [map_neg, w152844 w he]⟩
  inv_mem' := by
    rintro _ ⟨e, he, rfl⟩
    by_cases h0 : w915798 w (algebraMap E Φ e) = 0
    · rw [h0, inv_zero]
      exact ⟨0, by simp, by rw [map_zero, w254696]⟩
    have h1 : w (algebraMap E Φ e) = 1 :=
      le_antisymm he (not_lt.1 fun h => h0 ((w688505 w he).2 h))
    have w713276 : algebraMap E Φ e ≠ 0 := fun h => by simp [h] at h1
    have hi : w (algebraMap E Φ e⁻¹) = 1 := by rw [map_inv₀, map_inv₀, h1, inv_one]
    refine ⟨e⁻¹, hi.le, eq_inv_of_mul_eq_one_left ?_⟩
    rw [← w539692 w hi.le he, map_inv₀, inv_mul_cancel₀ w713276, w552920]

private theorem w874561 (w : Valuation Φ ℝ≥0) {q : IsLocalRing.ResidueField w.valuationSubring}
    (hq : q ∈ w741080 w (Set.range (algebraMap E Φ))) :
    ∃ e : E, w (algebraMap E Φ e) ≤ 1 ∧ w915798 w (algebraMap E Φ e) = q := by
  refine (Subfield.closure_le.2 ?_ : w741080 w (Set.range (algebraMap E Φ)) ≤ w795327 E w) hq
  rintro _ ⟨x, ⟨⟨e, rfl⟩, hx⟩, rfl⟩
  exact ⟨e, hx, rfl⟩

variable {E}

private theorem w222839 (w : Valuation Φ ℝ≥0) {g : ℕ} (t : Fin g → Φ) (ht : ∀ j, w (t j) ≤ 1)
    (P : MvPolynomial (Fin g) E) (hP : ∀ d, w (algebraMap E Φ (P.coeff d)) ≤ 1) :
    w (aeval t P) ≤ 1 ∧ w915798 w (aeval t P) = aeval (w915798 w ∘ t) (v044204 (w547214 E w) P) := by
  have hm : ∀ x, w x ≤ 1 → x ∈ w.valuationSubring := fun x hx => (w.mem_valuationSubring_iff x).2 hx
  obtain ⟨y, w198322⟩ : ∃ y : w.valuationSubring, y = ∑ d ∈ P.support,
      (⟨algebraMap E Φ (P.coeff d), hm _ (hP d)⟩ : w.valuationSubring) *
        ∏ i ∈ d.support, (⟨t i, hm _ (ht i)⟩ : w.valuationSubring) ^ d i := ⟨_, rfl⟩
  have hy : (y : Φ) = aeval t P := by
    rw [w877722 t P subset_rfl, w198322]
    change w.valuationSubring.subtype _ = _
    simp only [map_sum, map_mul, map_prod, map_pow]
    rfl
  have hle : w (aeval t P) ≤ 1 := hy ▸ (w.mem_valuationSubring_iff _).1 y.2
  refine ⟨hle, ?_⟩
  calc w915798 w (aeval t P) = IsLocalRing.residue w.valuationSubring y := by
        rw [w149892 w hle]
        exact congrArg _ (Subtype.ext hy.symm)
    _ = aeval (w915798 w ∘ t) (v044204 (w547214 E w) P) := by
        rw [w877722 _ _ (s := P.support) ?_, w198322]
        · simp only [map_sum, map_mul, map_prod, map_pow]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [v007950 _ (w263327 E w)]
          congr 1
          · change _ = w915798 w (algebraMap E Φ (P.coeff d))
            rw [w149892 w (hP d)]
          · refine Finset.prod_congr rfl fun i _ => ?_
            rw [Function.comp_apply, w149892 w (ht i)]
        · intro d hd
          rw [mem_support_iff, v007950 _ (w263327 E w)] at hd
          rw [mem_support_iff]
          intro h
          exact hd (by rw [h, w263327])

private theorem w505286 (w : Valuation Φ ℝ≥0) {g : ℕ} (t : Fin g → Φ) (ht : ∀ j, w (t j) ≤ 1)
    (hG : Dual.w549286 (w.comap (algebraMap E Φ)) w t) :
    AlgebraicIndependent (w741080 w (Set.range (algebraMap E Φ))) (w915798 w ∘ t) := by
  rw [algebraicIndependent_iff]
  intro Q hQ
  by_contra w713276
  have hex : ∀ q : w741080 w (Set.range (algebraMap E Φ)),
      ∃ e : E, w (algebraMap E Φ e) ≤ 1 ∧ w547214 E w e = q ∧ (q = 0 → e = 0) := by
    intro q
    by_cases h : q = 0
    · exact ⟨0, by simp, by rw [h, w263327], fun _ => rfl⟩
    · obtain ⟨e, he, hr⟩ := w874561 E w q.2
      exact ⟨e, he, Subtype.ext hr, fun h' => absurd h' h⟩
  choose lift w185260 w516245 w103622 using hex
  obtain ⟨P, w799076⟩ : ∃ P, P = v044204 lift Q := ⟨_, rfl⟩
  have hPc : ∀ d, P.coeff d = lift (Q.coeff d) := fun d => by
    rw [w799076, v007950 lift (w103622 0 rfl)]
  have hP : ∀ d, w (algebraMap E Φ (P.coeff d)) ≤ 1 := fun d => by rw [hPc]; exact w185260 _
  obtain ⟨hle, hres⟩ := w222839 w t ht P hP
  have hQ' : v044204 (w547214 E w) P = Q := by
    ext d
    rw [v007950 _ (w263327 E w), hPc, w516245]
  rw [hQ', hQ] at hres
  have hlt := (w688505 w hle).1 hres
  obtain ⟨d0, w579870⟩ := exists_coeff_ne_zero w713276
  have hu : w (algebraMap E Φ (P.coeff d0)) = 1 := by
    refine le_antisymm (hP d0) (not_lt.1 fun h => w579870 ?_)
    rw [← w516245 (Q.coeff d0), ← hPc d0]
    exact Subtype.ext ((w688505 w (hP d0)).2 h)
  have hmem : d0 ∈ P.support := by
    rw [mem_support_iff]
    intro h0
    rw [h0, map_zero, map_zero] at hu
    exact zero_ne_one hu
  rw [hG P] at hlt
  have h1 : (1 : ℝ≥0) ≤ P.support.sup fun d => (w.comap (algebraMap E Φ)) (P.coeff d) := by
    rw [← hu]
    exact Finset.le_sup (f := fun d => (w.comap (algebraMap E Φ)) (P.coeff d)) hmem
  exact lt_irrefl _ (h1.trans_lt hlt)

private theorem w980731 (w : Valuation Φ ℝ≥0) {g : ℕ} (t : Fin g → Φ) (ht : ∀ j, w (t j) ≤ 1)
    (hI : AlgebraicIndependent (w741080 w (Set.range (algebraMap E Φ))) (w915798 w ∘ t)) :
    Dual.w549286 (w.comap (algebraMap E Φ)) w t := by
  intro P
  rcases P.support.eq_empty_or_nonempty with he | w713276
  · obtain rfl := support_eq_empty.1 he
    simp
  obtain ⟨d0, w579870, hmax⟩ :=
    Finset.exists_max_image P.support (fun d => w (algebraMap E Φ (P.coeff d))) w713276
  have ha : P.coeff d0 ≠ 0 := mem_support_iff.1 w579870
  have hM : 0 < w (algebraMap E Φ (P.coeff d0)) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 ha
  have hbound : ∀ d, w (algebraMap E Φ (P.coeff d)) ≤ w (algebraMap E Φ (P.coeff d0)) := by
    intro d
    by_cases hd : d ∈ P.support
    · exact hmax d hd
    · rw [notMem_support_iff.1 hd, map_zero, map_zero]
      exact zero_le
  have hsup : (P.support.sup fun d => (w.comap (algebraMap E Φ)) (P.coeff d)) =
      w (algebraMap E Φ (P.coeff d0)) :=
    le_antisymm (Finset.sup_le fun d _ => hbound d)
      (Finset.le_sup (f := fun d => (w.comap (algebraMap E Φ)) (P.coeff d)) w579870)
  rw [hsup]
  obtain ⟨P', w073430⟩ : ∃ P', P' = C (P.coeff d0)⁻¹ * P := ⟨_, rfl⟩
  have hP' : ∀ d, w (algebraMap E Φ (P'.coeff d)) ≤ 1 := by
    intro d
    rw [w073430, coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀, inv_mul_le_iff₀ hM, mul_one]
    exact hbound d
  obtain ⟨hle, hres⟩ := w222839 w t ht P' hP'
  have w183632 : v044204 (w547214 E w) P' ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : MvPolynomial (Fin g) _ => p.coeff d0) h0
    rw [v007950 _ (w263327 E w), w073430, coeff_C_mul, inv_mul_cancel₀ ha, MvPolynomial.coeff_zero] at h1
    have h2 : w915798 w (algebraMap E Φ 1) = 0 := congrArg Subtype.val h1
    rw [map_one, w552920] at h2
    exact one_ne_zero h2
  have w107972 : w (aeval t P') = 1 := by
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    rw [(w688505 w hle).2 hlt] at hres
    exact w183632 (algebraicIndependent_iff.1 hI _ hres.symm)
  rw [w073430, map_mul, aeval_C, map_mul, map_inv₀, map_inv₀, inv_mul_eq_one₀ hM.ne'] at w107972
  exact w107972.symm

theorem w681010 : w696388 := by
  intro E Φ _ _ b w g t ht
  letI := b.toAlgebra
  exact ⟨w505286 w t ht, w980731 w t ht⟩

end w439130.w611278.w561494.w905897
