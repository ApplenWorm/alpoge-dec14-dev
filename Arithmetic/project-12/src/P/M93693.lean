import P.M85346

noncomputable section

namespace w439130.w057554

open Classical w439130.w469703 Polynomial IntermediateField Module

namespace w427570

theorem w170260 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  have h : (p : PadicAlgCl p) = ((p : ℚ_[p]) : PadicAlgCl p) := by
    exact (map_natCast _ p).symm
  rw [h, PadicAlgCl.norm_extends, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem w540710 (p : ℕ) [Fact p.Prime] (c : PadicAlgCl p) (hc : ‖c‖ < 1) :
    ∃ ρ : PadicAlgCl p, w668408 c 0 ρ := by
  by_cases hc0 : c = 0
  · subst hc0
    refine ⟨(p : PadicAlgCl p), Or.inr rfl, ?_, w170260 p, ?_⟩
    · exact_mod_cast (Fact.out : p.Prime).ne_zero
    · simp only [norm_zero, max_eq_right (norm_nonneg _)]
      exact norm_pos_iff.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  · obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) (by norm_num)
    have hn : ‖ρ‖ ^ 2 = ‖c‖ := by rw [← norm_pow, hρ]
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    have w401770 : ρ ≠ 0 := by rintro rfl; simp at hρ; exact hc0 hρ.symm
    have w083854 : 0 < ‖ρ‖ := norm_pos_iff.mpr w401770
    have w653026 : ‖ρ‖ < 1 := by
      by_contra h
      replace h := le_of_not_gt h
      have : 1 ≤ ‖ρ‖ ^ 2 := one_le_pow₀ h
      linarith
    refine ⟨ρ, Or.inr rfl, w401770, w653026, ?_⟩
    simp only [norm_zero, max_eq_right (norm_nonneg _)]
    rw [← hn]
    nlinarith

theorem w375417 {p : ℕ} [Fact p.Prime] {A B : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (m : Fin 3 →₀ ℕ) :
    ‖(A * B).coeff m‖ ≤ 1 := by
  classical
  rw [MvPolynomial.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
  rw [norm_mul]
  calc _ ≤ 1 * 1 := mul_le_mul (hA _) (hB _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem w072307 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η s t : F} {c : PadicAlgCl p} (hs : s ∈ v807956 z c η) (ht : t ∈ v807956 z c η) :
    s * t ∈ v807956 z c η := by
  classical
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hs
  obtain ⟨A', B', hA', hB', w632791, rfl⟩ := ht
  refine ⟨A * A', B * B', w375417 hA hA', w375417 hB hB', ?_, ?_⟩
  · have h : (B * B').coeff 0 = B.coeff 0 * B'.coeff 0 := by
      exact map_mul MvPolynomial.constantCoeff B B'
    rw [h, norm_mul, hB0, w632791, one_mul]
  · rw [div_mul_div_comm, map_mul, map_mul]

theorem w418350 (p : ℕ) [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    ∃ (κ : PadicAlgCl p) (A' : MvPolynomial (Fin 3) (PadicAlgCl p)),
      (∀ m, ‖A'.coeff m‖ ≤ 1) ∧ A = MvPolynomial.C κ * A' := by
  by_cases hA : A = 0
  · exact ⟨0, 0, fun m => by simp, by simp [hA]⟩
  obtain ⟨m0, hm0, hmax⟩ := A.support.exists_max_image (fun m => ‖A.coeff m‖)
    (MvPolynomial.support_nonempty.mpr hA)
  have hκ : A.coeff m0 ≠ 0 := MvPolynomial.mem_support_iff.mp hm0
  refine ⟨A.coeff m0, MvPolynomial.C (A.coeff m0)⁻¹ * A, fun m => ?_, ?_⟩
  · rw [MvPolynomial.coeff_C_mul, norm_mul, norm_inv]
    have hpos : 0 < ‖A.coeff m0‖ := norm_pos_iff.mpr hκ
    rw [inv_mul_le_iff₀ hpos, mul_one]
    by_cases hm : m ∈ A.support
    · exact hmax m hm
    · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]; exact hpos.le
  · rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hκ, MvPolynomial.C_1, one_mul]

theorem w905844 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c : PadicAlgCl p} {A : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A ∈ v807956 z c η := by
  refine ⟨A, 1, hA, fun m => ?_, ?_, ?_⟩
  · rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  · simp
  · simp

theorem w797859 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c : PadicAlgCl p} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ)
    (g : F) : ∃ (κ : PadicAlgCl p) (s t : F), s ∈ v807956 z c η ∧ t ∈ v807956 z c η ∧ t ≠ 0 ∧
      g = algebraMap (PadicAlgCl p) F κ * s / t := by
  have hg :
      g ∈ adjoin (PadicAlgCl p) (Set.range ![z, algebraMap (PadicAlgCl p) F c / z, η]) := by
    have h1 : g ∈ (PadicAlgCl p)⟮z, η⟯ := by rw [hE.gen]; trivial
    refine adjoin_le_iff.mpr ?_ h1
    intro x hx
    apply subset_adjoin
    rcases hx with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_range_iff _ _ g).mp hg
  by_cases hg0 : g = 0
  · refine ⟨0, 0, 1, ?_, ?_, one_ne_zero, by simp [hg0]⟩
    · simpa using w905844 p (z := z) (η := η) (c := c) (A := 0) (fun m => by simp)
    · simpa using w905844 p (z := z) (η := η) (c := c) (A := 1)
        (fun m => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp)
  obtain ⟨w551598, r', hr', rfl⟩ := w418350 p r
  obtain ⟨κs, s', hs', rfl⟩ := w418350 p s
  simp only [map_mul, MvPolynomial.aeval_C] at hrs
  have hden : algebraMap (PadicAlgCl p) F κs *
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] s' ≠ 0 := by
    intro h; apply hg0; rw [hrs, h, div_zero]
  have hκs : algebraMap (PadicAlgCl p) F κs ≠ 0 := left_ne_zero_of_mul hden
  have ht : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] s' ≠ 0 :=
    right_ne_zero_of_mul hden
  refine ⟨w551598 / κs, _, _, w905844 p hr', w905844 p hs', ht, ?_⟩
  rw [hrs, map_div₀]
  field_simp

theorem w116510 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hl : w553964 γ < w553964 δ) : γ < δ := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨d, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  simp only [w553964, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe]
  show Multiplicative.toAdd g < Multiplicative.toAdd d
  rw [Prod.Lex.lt_iff]
  exact Or.inl hl

theorem w056563 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hl : w553964 γ = w553964 δ) (ho : w875373 γ = w875373 δ) :
    γ = δ := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨d, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  simp only [w553964, w875373, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem w967530 : w553964 (1 : Γ) = 0 ∧ w875373 (1 : Γ) = 0 := by
  have h : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h]
  simp only [w553964, w875373, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_one]
  exact ⟨rfl, by simp⟩

theorem w181565 {γ : Γ} (hl : w553964 γ = 0) (ho : w875373 γ = 1) : γ < 1 := by
  have hγ : γ ≠ 0 := by rintro rfl; simp [w875373] at ho
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  simp only [w553964, w875373, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  show Multiplicative.toAdd g < Multiplicative.toAdd 1
  rw [Prod.Lex.lt_iff]
  right
  simp only [toAdd_one]
  constructor
  · simpa using hl
  · show _ < (0 : ℤ)
    omega

theorem w036440 {F : Type} [Field F] (w : Valuation F Γ) {a b a' b' : F}
    (h : w (a - b) < 1) (hb : w b ≤ 1) (h' : w (a' - b') < 1) (hb' : w b' ≤ 1) :
    w (a * a' - b * b') < 1 := by
  have ha : w a ≤ 1 := by
    have e : a = (a - b) + b := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le h.le hb)
  have e : a * a' - b * b' = a * (a' - b') + (a - b) * b' := by ring
  rw [e]
  apply w.map_add_lt
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) h'
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hb') h

theorem w502953 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a - b) < 1) (hb : w b ≤ 1) (n : ℕ) : w (a ^ n - b ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact w036440 w ih (by rw [map_pow]; exact pow_le_one' hb n) h hb

theorem w205769 {F α : Type} [Field F] (w : Valuation F Γ) (s : Finset α) (a b : α → F)
    (h : ∀ i ∈ s, w (a i - b i) < 1) (hb : ∀ i ∈ s, w (b i) ≤ 1) :
    w (∏ i ∈ s, a i - ∏ i ∈ s, b i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hs : ∀ i ∈ s, w (b i) ≤ 1 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    exact w036440 w (h j (Finset.mem_insert_self j s)) (hb j (Finset.mem_insert_self j s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) hs)
      (by rw [map_prod]; exact Finset.prod_le_one fun i hi => hs i hi)

theorem w991472 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Valuation F Γ)
    (hw : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → w (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (g : Fin 3 → F) (hg : ∀ i, w (g i) ≤ 1) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) : w (MvPolynomial.aeval g A) ≤ 1 := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  apply w.map_sum_le
  intro d _
  rw [map_mul, map_prod]
  exact mul_le_one' (hw _ (hA d)) (Finset.prod_le_one fun i _ => by
    rw [map_pow]; exact pow_le_one' (hg i) _)

theorem w423509 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Valuation F Γ)
    (hw : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → w (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (g : Fin 3 → F) (x : Fin 3 → PadicAlgCl p) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hg : ∀ i, w (g i - algebraMap (PadicAlgCl p) F (x i)) < 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    w (MvPolynomial.aeval g A - algebraMap (PadicAlgCl p) F (MvPolynomial.eval x A)) < 1 := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq,
    MvPolynomial.eval_eq, map_sum, ← Finset.sum_sub_distrib]
  apply w.map_sum_lt one_ne_zero
  intro d _
  rw [map_mul, map_prod, ← mul_sub, map_mul]
  simp only [map_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (hw _ (hA d))) (by
    exact w205769 w _ _ _ (fun i _ => w502953 w (hg i) (hw _ (hx i)) _)
      (fun i _ => by rw [map_pow]; exact pow_le_one' (hw _ (hx i)) _))

theorem w929947 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c)
    (a ρ : PadicAlgCl p) {s t : PadicAlgCl p} (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact absurd h (not_lt.mpr (norm_nonneg _))
  have hvt : H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht)
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact lt_of_le_of_ne zero_le (Ne.symm hvt)
  · apply w116510 ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hs)) hvt
    rw [H.norm, H.norm]
    exact Real.log_lt_log (norm_pos_iff.mpr hs) h

theorem w335103 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c)
    (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (h : ‖t‖ < 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) < 1 := by
  have := w929947 p H a ρ (s := t) (t := 1) (by rwa [norm_one])
  rwa [map_one, map_one] at this

theorem w499236 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c)
    (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (h : ‖t‖ = 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) = 1 := by
  have ht : t ≠ 0 := by rintro rfl; simp at h
  apply w056563 ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht)) one_ne_zero
  · rw [H.norm, h, Real.log_one, w967530.1]
  · rw [H.real, w967530.2]

theorem w861152 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c)
    (a ρ : PadicAlgCl p) (t : PadicAlgCl p) (h : ‖t‖ ≤ 1) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
  rcases h.lt_or_eq with h | h
  · exact (w335103 p H a ρ h).le
  · exact (w499236 p H a ρ h).le

theorem w579703 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : w877358 (PadicAlgCl p) u) {t : PadicAlgCl p} (ht : t ≠ 0) :
    u (algebraMap (PadicAlgCl p) F t) = 1 :=
  w056563 ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht)) one_ne_zero
    (by rw [hu.1, w967530.1]) (by rw [hu.2, w967530.2])

theorem w712335 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Valuation F Γ) (hw : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → w (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (g : Fin 3 → F) (x : Fin 3 → PadicAlgCl p) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hg : ∀ i, w (g i - algebraMap (PadicAlgCl p) F (x i)) < 1)
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (hB : ∀ m, ‖B.coeff m‖ ≤ 1)
    (h1 : w (algebraMap (PadicAlgCl p) F (MvPolynomial.eval x B)) = 1) :
    w (MvPolynomial.aeval g A / MvPolynomial.aeval g B) ≤ 1 := by
  have w053551 : ∀ i, w (g i) ≤ 1 := fun i => by
    have e : g i = (g i - algebraMap (PadicAlgCl p) F (x i)) +
        algebraMap (PadicAlgCl p) F (x i) := by
      ring
    rw [e]
    exact (w.map_add _ _).trans (max_le (hg i).le (hw _ (hx i)))
  have hB1 : w (MvPolynomial.aeval g B) = 1 := by
    have := w423509 p w hw g x hx hg B hB
    rw [← h1] at this
    exact (w.map_eq_of_sub_lt this).trans h1
  rw [map_div₀, hB1, div_one]
  exact w991472 p w hw g w053551 A hA

theorem w141983 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c)
    (x : Fin 3 → PadicAlgCl p) (hx : ∀ i, ‖x i‖ < 1) (B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) : MvPolynomial.eval x B ≠ 0 := by
  have h := w423509 p (H.v 0 0) (w861152 p H 0 0) (algebraMap (PadicAlgCl p) F ∘ x) 0
    (fun i => by simp)
    (fun i => by
      rw [Function.comp_apply, Pi.zero_apply, map_zero, sub_zero]
      exact w335103 p H 0 0 (hx i)) B hB
  rw [MvPolynomial.aeval_algebraMap_apply,
    show MvPolynomial.aeval x B = MvPolynomial.eval x B from rfl,
    MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] at h
  intro h0
  rw [h0, map_zero, zero_sub, Valuation.map_neg, w499236 p H 0 0 hB0] at h
  exact lt_irrefl _ h

theorem w649313 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η)
    (hs : s ∈ v807956 z c η) : (∀ a ρ, w668408 c a ρ → H.v a ρ s ≤ 1) ∧ ∀ a, w231743 c a → H.u a s ≤ 1 := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hs
  refine ⟨fun a ρ w223311 => ?_, fun a ha => ?_⟩
  · have w350689 : ‖a‖ < 1 := by
      rcases w223311.1 with h | h
      · exact h.1
      · rw [h, norm_zero]
        exact zero_lt_one
    have hρ := w223311.2.1
    have w891286 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).mpr hρ
    have hz : aeval ((z - algebraMap (PadicAlgCl p) F a) / algebraMap (PadicAlgCl p) F ρ)
        (Polynomial.C ρ * Polynomial.X + Polynomial.C a) = z := by
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      field_simp
      ring
    have w573381 := H.w290733 a ρ w223311 (Polynomial.C ρ * Polynomial.X + Polynomial.C a)
    rw [hz] at w573381
    have w922698 : H.v a ρ z < 1 := by
      rw [w573381, Finset.sup_lt_iff (lt_of_le_of_lt bot_le zero_lt_one)]
      intro n _
      apply w335103 p H a ρ
      rcases n with _ | _ | n <;> simp [Polynomial.coeff_C, w350689, w223311.2.2.1]
    have hle : ∀ n, (Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff n ≠ 0 →
        H.v a ρ (algebraMap (PadicAlgCl p) F
          ((Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff n)) ≤ H.v a ρ z :=
      fun n hn => by
        rw [w573381]
        exact Finset.le_sup (f := fun n =>
          H.v a ρ (algebraMap (PadicAlgCl p) F
            ((Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff n)))
          (Polynomial.mem_support_iff.mpr hn)
    have hzρ : H.v a ρ (algebraMap (PadicAlgCl p) F ρ) ≤ H.v a ρ z := by
      have := hle 1 (by simp [hρ])
      simpa using this
    have hc1 : H.v a ρ (algebraMap (PadicAlgCl p) F c / z) < 1 := by
      by_cases hc : c = 0
      · subst hc
        simp
      · have hlt : H.v a ρ (algebraMap (PadicAlgCl p) F c) < H.v a ρ z := by
          rcases lt_max_iff.mp w223311.2.2.2 with h | h
          · have ha0 : a ≠ 0 := by
              rintro rfl
              rw [norm_zero] at h
              exact absurd h (not_lt.mpr (norm_nonneg _))
            have hza : H.v a ρ (algebraMap (PadicAlgCl p) F a) ≤ H.v a ρ z := by
              have := hle 0 (by simp [Polynomial.coeff_C, ha0])
              simpa [Polynomial.coeff_C] using this
            exact (w929947 p H a ρ h).trans_le hza
          · exact (w929947 p H a ρ h).trans_le hzρ
        rw [map_div₀, div_lt_one₀ (lt_of_le_of_lt zero_le hlt)]
        exact hlt
    refine w712335 p (H.v a ρ) (w861152 p H a ρ)
      ![z, algebraMap (PadicAlgCl p) F c / z, η] 0
      (fun i => by simp) (fun i => ?_) A B hA hB ?_
    · fin_cases i
      · simpa using w922698
      · simpa using hc1
      · simpa using hF.small a ρ w223311
    · rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
      exact w499236 p H a ρ hB0
  · obtain ⟨hP, w088828⟩ := H.place a ha
    obtain ⟨e, he, w219420⟩ := hF.value a ha
    have hw : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → H.u a (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
      fun t _ => by
      by_cases ht : t = 0
      · rw [ht, map_zero, map_zero]
        exact zero_le
      · exact (w579703 p hP ht).le
    have hza : H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := w181565 (hP.1 _) w088828
    have hca : ‖c / a‖ < 1 := by
      rcases ha.2 with h | h
      · rw [h, zero_div, norm_zero]
        exact zero_lt_one
      · have : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg _) h
        rw [norm_div, div_lt_one this]
        exact h
    have hcz : H.u a (algebraMap (PadicAlgCl p) F c / z -
        algebraMap (PadicAlgCl p) F (c / a)) < 1 := by
      rcases ha.2 with h | h
      · subst h
        simp
      · have ha0 : a ≠ 0 := by
          rintro rfl
          rw [norm_zero] at h
          exact absurd h (not_lt.mpr (norm_nonneg _))
        have hua : H.u a (algebraMap (PadicAlgCl p) F a) = 1 := w579703 p hP ha0
        have w769121 : H.u a z = 1 := by
          rw [(H.u a).map_eq_of_sub_lt (x := algebraMap (PadicAlgCl p) F a) (y := z)
            (by rw [hua]; exact hza), hua]
        have w333658 : z ≠ 0 := (Valuation.ne_zero_iff _).mp (by rw [w769121]; exact one_ne_zero)
        have hI0 : algebraMap (PadicAlgCl p) F a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
        have e : algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (c / a) =
            algebraMap (PadicAlgCl p) F c * (algebraMap (PadicAlgCl p) F a - z) /
              (z * algebraMap (PadicAlgCl p) F a) := by
          rw [map_div₀]
          field_simp
        rw [e, map_div₀, map_mul, map_mul, w769121, hua, one_mul, div_one, Valuation.map_sub_swap]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hw c (le_of_lt (lt_trans h ha.1)))) hza
    refine w712335 p (H.u a) hw ![z, algebraMap (PadicAlgCl p) F c / z, η] ![a, c / a, e]
      (fun i => ?_)
      (fun i => ?_) A B hA hB (w579703 p hP (w141983 p H ![a, c / a, e]
        (fun i => ?_) B hB hB0))
    · fin_cases i
      exacts [ha.1.le, hca.le, he.le]
    · fin_cases i
      exacts [hza, hcz, w219420]
    · fin_cases i
      exacts [ha.1, hca, he]

theorem w533856 (γ : Γ) (h0 : γ ≠ 0) (w088828 : w875373 γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex (w553964 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx : ((x : Γ) ≠ 0) := h0
  simp only [w875373, w553964, dite_eq_right hx, WithZero.unzero_coe, neg_eq_zero] at w088828 ⊢
  rw [← w088828]
  rfl

theorem w738855 (γ γ' : Γ) (h0 : γ ≠ 0) (w918091 : γ' ≠ 0) (w088828 : w875373 γ = 0) (w278936 : w875373 γ' = 0) :
    (w553964 γ < w553964 γ' → γ < γ') ∧ (w553964 γ ≤ w553964 γ' → γ ≤ γ') := by
  have e := w533856 γ h0 w088828
  have e' := w533856 γ' w918091 w278936
  constructor
  · intro h
    calc γ = _ := e
      _ < ((Multiplicative.ofAdd (toLex (w553964 γ', (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
          WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr
          (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)))
      _ = γ' := e'.symm
  · intro h
    calc γ = _ := e
      _ ≤ ((Multiplicative.ofAdd (toLex (w553964 γ', (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
          WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr
          (Prod.Lex.toLex_le_toLex.mpr (h.lt_or_eq.imp id fun h' => ⟨h', le_rfl⟩)))
      _ = γ' := e'.symm

theorem w681790 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c)
    (a ρ : PadicAlgCl p) {t t' : PadicAlgCl p} (ht' : t' ≠ 0) :
    (‖t‖ < ‖t'‖ →
      H.v a ρ (algebraMap (PadicAlgCl p) F t) < H.v a ρ (algebraMap (PadicAlgCl p) F t'))
    ∧ (‖t‖ ≤ ‖t'‖ →
      H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ H.v a ρ (algebraMap (PadicAlgCl p) F t')) := by
  have w713276 : ∀ s : PadicAlgCl p, s ≠ 0 → H.v a ρ (algebraMap (PadicAlgCl p) F s) ≠ 0 := by
    intro s hs h
    exact hs ((map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mp
      ((Valuation.zero_iff _).mp h))
  by_cases ht : t = 0
  · subst ht
    simp only [map_zero]
    have := w713276 t' ht'
    exact ⟨fun _ => zero_lt_iff.mpr this, fun _ => zero_le⟩
  have hc := w738855 _ _ (w713276 t ht) (w713276 t' ht') (H.real a ρ _) (H.real a ρ _)
  rw [H.norm, H.norm] at hc
  exact ⟨fun h => hc.1 (Real.log_lt_log (norm_pos_iff.mpr ht) h),
    fun h => hc.2 (Real.log_le_log (norm_pos_iff.mpr ht) h)⟩

theorem w241630 {F Γ₀ : Type} [Field F] [LinearOrderedCommMonoidWithZero Γ₀]
    {R : Type} [CommRing R] [Algebra R F] (v : Valuation F Γ₀) (x : Fin 3 → F)
    (hx : ∀ i, v (x i) < 1) (Q : MvPolynomial (Fin 3) R)
    (hQ : ∀ m, v (algebraMap R F (Q.coeff m)) ≤ 1) (h0 : Q.coeff 0 = 0) :
    v (MvPolynomial.aeval x Q) < 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine v.map_sum_lt (lt_of_le_of_lt zero_le (hx 0)).ne' fun m hm => ?_
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.mp hm) h0
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hm0 (Finsupp.ext fun i => by simp [hc i])
  rw [v.map_mul, map_prod v]
  have hP : ∏ i, v (x i ^ m i) < 1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have h1 : v (x j ^ m j) < 1 := by
      rw [v.map_pow]; exact pow_lt_one₀ zero_le (hx j) hj
    have h2 : ∏ i ∈ Finset.univ.erase j, v (x i ^ m i) ≤ 1 :=
      Finset.prod_le_one fun i _ => by rw [v.map_pow]; exact pow_le_one' (hx i).le _
    calc v (x j ^ m j) * ∏ i ∈ Finset.univ.erase j, v (x i ^ m i)
        ≤ v (x j ^ m j) * 1 := mul_le_mul_right h2 _
      _ < 1 := by rw [mul_one]; exact h1
  calc v (algebraMap R F (Q.coeff m)) * ∏ i, v (x i ^ m i) ≤ 1 * ∏ i, v (x i ^ m i) :=
        mul_le_mul_left (hQ m) _
    _ < 1 := by rw [one_mul]; exact hP

theorem w737448 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η)
    (hs : s ∈ v807956 z c η) {a ρ : PadicAlgCl p} (hA : w668408 c a ρ) (h1 : H.v a ρ s = 1) :
    s⁻¹ ∈ v807956 z c η := by
  classical
  set ι := algebraMap (PadicAlgCl p) F with hι
  set v := H.v a ρ with w573381
  obtain ⟨A, B, hA1, hB1, hB0, rfl⟩ := hs
  set x : Fin 3 → F := ![z, ι c / z, η] with hx
  have w754179 : (1 : PadicAlgCl p) ≠ 0 := one_ne_zero
  have hv1 : v (ι 1) = 1 := by rw [map_one, map_one]
  have hint : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → v (ι t) ≤ 1 := fun t ht => by
    rw [← hv1]; exact (w681790 p H a ρ w754179).2 (by rw [norm_one]; exact ht)
  have w387345 : ∀ t : PadicAlgCl p, ‖t‖ < 1 → v (ι t) < 1 := fun t ht => by
    rw [← hv1]; exact (w681790 p H a ρ w754179).1 (by rw [norm_one]; exact ht)
  obtain ⟨hIn, w401770, w653026, w672386⟩ := hA
  have w350689 : ‖a‖ < 1 := by
    rcases hIn with h | h
    · exact h.1
    · rw [h, norm_zero]; exact zero_lt_one
  set P : (PadicAlgCl p)[X] := Polynomial.C ρ * Polynomial.X + Polynomial.C a with hP
  have hPz : aeval ((z - ι a) / ι ρ) P = z := by
    have : ι ρ ≠ 0 := (map_ne_zero_iff _ ι.injective).mpr w401770
    simp only [hP, map_add, map_mul, aeval_C, aeval_X]
    field_simp
    ring
  have hg := H.w290733 a ρ ⟨hIn, w401770, w653026, w672386⟩ P
  rw [hPz] at hg
  have w639332 : ∀ n, P.coeff n = (if n = 1 then ρ else 0) + (if n = 0 then a else 0) := by
    intro n
    simp only [hP, coeff_add, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> simp_all
  have w922698 : v z < 1 := by
    rw [hg]
    have hbot : (⊥ : Γ) < 1 := by
      rw [show (⊥ : Γ) = 0 from rfl]; exact zero_lt_one
    refine (Finset.sup_lt_iff hbot).mpr fun n _ => w387345 _ ?_
    · rw [w639332]
      split_ifs <;> simp_all
  have w970267 : v (ι ρ) ≤ v z := by
    rw [hg]
    have h1 : (1 : ℕ) ∈ P.support := by
      rw [Polynomial.mem_support_iff, w639332]; simpa using w401770
    have := Finset.le_sup (f := fun n => v (ι (P.coeff n))) h1
    simpa [w639332] using this
  have hcz : v (ι c) < v z := by
    rcases lt_max_iff.mp w672386 with h | h
    · have ha0 : a ≠ 0 := by
        rintro rfl; rw [norm_zero] at h; exact absurd h (not_lt.mpr (norm_nonneg _))
      have w852336 : v (ι a) ≤ v z := by
        rw [hg]
        have h0 : (0 : ℕ) ∈ P.support := by
          rw [Polynomial.mem_support_iff, w639332]; simpa using ha0
        have := Finset.le_sup (f := fun n => v (ι (P.coeff n))) h0
        simpa [w639332] using this
      exact lt_of_lt_of_le ((w681790 p H a ρ ha0).1 h) w852336
    · exact lt_of_lt_of_le ((w681790 p H a ρ w401770).1 h) w970267
  have hzpos : 0 < v z := lt_of_le_of_lt zero_le hcz
  have hxs : ∀ i, v (x i) < 1 := by
    intro i
    fin_cases i
    · exact w922698
    · show v (ι c / z) < 1
      rw [map_div₀]
      exact (div_lt_one₀ hzpos).mpr hcz
    · exact hF.small a ρ ⟨hIn, w401770, w653026, w672386⟩
  have hsplit : ∀ Q : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖Q.coeff m‖ ≤ 1) →
      MvPolynomial.aeval x Q = ι (Q.coeff 0) + MvPolynomial.aeval x (Q - MvPolynomial.C (Q.coeff 0))
      ∧ v (MvPolynomial.aeval x (Q - MvPolynomial.C (Q.coeff 0))) < 1 := by
    intro Q hQ
    refine ⟨by rw [map_sub, MvPolynomial.aeval_C]; ring, ?_⟩
    refine w241630 v x hxs _ (fun m => hint _ ?_) (by simp)
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
    split_ifs with h
    · subst h; simp
    · simpa using hQ m
  obtain ⟨eB, hB⟩ := hsplit B hB1
  obtain ⟨eA, hA⟩ := hsplit A hA1
  have w632791 : B.coeff 0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hB0; exact zero_ne_one hB0
  have w074818 : v (ι (B.coeff 0)) = 1 := by
    rw [← hv1]
    exact le_antisymm ((w681790 p H a ρ w754179).2 (by rw [hB0, norm_one]))
      ((w681790 p H a ρ w632791).2 (by rw [hB0, norm_one]))
  have w847921 : v (MvPolynomial.aeval x B) = 1 := by
    rw [eB, v.map_add_eq_of_lt_left (by rw [w074818]; exact hB), w074818]
  have w587252 : MvPolynomial.aeval x B ≠ 0 := by
    intro h; rw [h, map_zero] at w847921; exact zero_ne_one w847921
  have w671926 : ‖A.coeff 0‖ = 1 := by
    refine le_antisymm (hA1 0) (not_lt.mp fun hlt => ?_)
    have w057364 : v (MvPolynomial.aeval x A) < 1 := by
      rw [eA]; exact v.map_add_lt (w387345 _ hlt) hA
    rw [map_div₀, w847921, div_one] at h1
    exact absurd h1 w057364.ne
  refine ⟨B, A, hB1, hA1, w671926, ?_⟩
  rw [inv_div]

theorem w503634 {γ : Γ} (h0 : γ ≠ 0) (hl : w553964 γ = 0) (ho : w875373 γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold w553964 at hl
  unfold w875373 at ho
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have hx : ofLex (Multiplicative.toAdd x) = (0, 0) := Prod.ext hl (by omega)
  have : x = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    rw [hx]; rfl
  rw [this]; rfl

theorem w401048 {γ : Γ} (hl : w553964 γ = 0) (ho : 0 < w875373 γ) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold w553964 at hl
  unfold w875373 at ho
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  show Multiplicative.toAdd x < Multiplicative.toAdd (1 : Multiplicative (ℝ ×ₗ ℤ))
  rw [toAdd_one, Prod.Lex.lt_iff]
  right
  exact ⟨hl, by show _ < (0 : ℤ); omega⟩

theorem w599937 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : w877358 (PadicAlgCl p) u) {s : PadicAlgCl p} (hs : s ≠ 0) :
    u (algebraMap (PadicAlgCl p) F s) = 1 :=
  w503634 (by simpa using hs) (hu.1 _) (hu.2 s)

theorem w890360 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : w877358 (PadicAlgCl p) u) {z : F} {a : PadicAlgCl p}
    (hz : u (z - algebraMap (PadicAlgCl p) F a) < 1) (S : (PadicAlgCl p)[X]) :
    u (aeval z S) ≤ 1 := by
  have hc : ∀ s : PadicAlgCl p, u (algebraMap (PadicAlgCl p) F s) ≤ 1 := fun s => by
    by_cases hs : s = 0
    · simp [hs]
    · exact (w599937 hu hs).le
  have w922698 : u z ≤ 1 := by
    have : z = (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F a := by ring
    rw [this]
    exact (u.map_add _ _).trans (max_le hz.le (hc a))
  rw [aeval_eq_sum_range]
  refine u.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hc _) (pow_le_one' w922698 i)

theorem w064990 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : w877358 (PadicAlgCl p) u) {z : F} {a : PadicAlgCl p}
    (hz : u (z - algebraMap (PadicAlgCl p) F a) < 1) {R : (PadicAlgCl p)[X]} (hR : R.eval a ≠ 0) :
    u (aeval z R) = 1 := by
  have hd : X - C a ∣ R - C (R.eval a) := by
    rw [dvd_iff_isRoot]; simp
  obtain ⟨S, hS⟩ := hd
  have e := congrArg (aeval z) hS
  simp only [map_sub, map_mul, aeval_X, aeval_C] at e
  rw [← w599937 hu hR]
  apply Valuation.map_eq_of_sub_lt
  rw [e, w599937 hu hR, map_mul]
  calc u (z - algebraMap (PadicAlgCl p) F a) * u (aeval z S)
      ≤ u (z - algebraMap (PadicAlgCl p) F a) := mul_le_of_le_one_right' (w890360 hu hz S)
    _ < 1 := hz

theorem w013253 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η g : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η)
    (hg : g ≠ 0) : {a | w231743 c a ∧ w875373 (H.u a g) ≠ 0}.Finite := by
  obtain ⟨P, Q, -, w217862⟩ := H.split g hg
  refine (P * Q).roots.toFinset.finite_toSet.subset ?_
  rintro a ⟨ha, w088828⟩
  obtain ⟨w618899, w922698⟩ := H.place a ha
  have hz : H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 :=
    w401048 (w618899.1 _) (by rw [w922698]; norm_num)
  obtain ⟨t, ht, hut⟩ := w217862 a ha
  have w038255 : (1 + t : PadicAlgCl p) ≠ 0 := by
    intro h
    have : t = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at ht
    exact lt_irrefl _ ht
  have hh : H.u a (g * aeval z Q / aeval z P) = 1 := by
    rw [← w599937 w618899 w038255]
    apply Valuation.map_eq_of_sub_lt
    rw [w599937 w618899 w038255, map_add, map_one, ← sub_sub]
    exact hut
  have hP : aeval z P ≠ 0 := by
    intro h0; rw [h0, div_zero, map_zero] at hh; exact zero_ne_one hh
  have hQ : aeval z Q ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_div, map_zero] at hh; exact zero_ne_one hh
  have hP0 : P ≠ 0 := by rintro rfl; exact hP (map_zero _)
  have w307765 : Q ≠ 0 := by rintro rfl; exact hQ (map_zero _)
  simp only [Finset.mem_coe, Multiset.mem_toFinset,
    mem_roots (mul_ne_zero hP0 w307765), IsRoot.def, eval_mul]
  by_contra w713276
  obtain ⟨hPa, hQa⟩ := mul_ne_zero_iff.mp w713276
  have hg' : g = g * aeval z Q / aeval z P * aeval z P / aeval z Q := by
    field_simp
  apply w088828
  rw [hg', map_div₀, map_mul, hh, w064990 w618899 hz hPa, w064990 w618899 hz hQa]
  unfold w875373
  simp
  rfl

def w549477 (p : ℕ) [Fact p.Prime] : Subring (PadicAlgCl p) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_setOf_eq, norm_mul] at *
    exact mul_le_one₀ hx (norm_nonneg _) hy
  one_mem' := by simp
  add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  zero_mem' := by simp
  neg_mem' {x} hx := by simpa using hx

theorem w957589 {γ : Γ} (h : γ ≠ 0) (hl : w553964 γ = 0) (ho : w875373 γ = 0) : γ = 1 := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [w553964, w875373, h, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  have hx : ofLex (Multiplicative.toAdd g) = (0, 0) := Prod.ext hl (by omega)
  have : Multiplicative.toAdd g = toLex (0, 0) := by rw [← toLex_ofLex (Multiplicative.toAdd g), hx]
  exact toAdd_eq_zero.mp this

theorem w154107 {γ : Γ} (h : γ ≠ 0) (hl : w553964 γ = 0) (ho : 0 < w875373 γ) : γ < 1 := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [w553964, w875373, h, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  change Multiplicative.toAdd g < toLex ((0 : ℝ), (0 : ℤ))
  rw [← toLex_ofLex (Multiplicative.toAdd g)]
  rw [Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨hl, by omega⟩

theorem w033538 (p : ℕ) [Fact p.Prime] (x : PadicAlgCl p) : x ∈ w549477 p ↔ ‖x‖ ≤ 1 :=
  Iff.rfl

theorem w844002 (p : ℕ) [Fact p.Prime] (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1)
    (P : MvPolynomial (Fin 3) (w549477 p)) :
    ‖MvPolynomial.eval₂ (w549477 p).subtype q P -
      ((MvPolynomial.constantCoeff P : w549477 p) : PadicAlgCl p)‖ < 1 := by
  induction P using MvPolynomial.induction_on with
  | C t => simp
  | add P Q hP hQ =>
    refine lt_of_le_of_lt (le_of_eq (congrArg norm ?_))
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hP hQ))
    simp only [MvPolynomial.eval₂_add, map_add, Subring.coe_add]
    ring
  | mul_X P n hP =>
    have h2 : ‖((MvPolynomial.constantCoeff P : w549477 p) : PadicAlgCl p)‖ ≤ 1 :=
      (MvPolynomial.constantCoeff P).2
    have h1 : ‖MvPolynomial.eval₂ (w549477 p).subtype q P‖ ≤ 1 := by
      have h3 := IsUltrametricDist.norm_add_le_max
        (MvPolynomial.eval₂ (w549477 p).subtype q P -
          ((MvPolynomial.constantCoeff P : w549477 p) : PadicAlgCl p))
        ((MvPolynomial.constantCoeff P : w549477 p) : PadicAlgCl p)
      rw [sub_add_cancel] at h3
      exact h3.trans (max_le hP.le h2)
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.constantCoeff_X,
      mul_zero, ZeroMemClass.coe_zero, sub_zero, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1) (hq n)

theorem w616437 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1)
    (P : MvPolynomial (Fin 3) (w549477 p)) :
    ∃ P' : Fin 3 → MvPolynomial (Fin 3) (w549477 p),
      MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (w549477 p).subtype) x P -
        algebraMap (PadicAlgCl p) F (MvPolynomial.eval₂ (w549477 p).subtype q P) =
      ∑ i, (x i - algebraMap (PadicAlgCl p) F (q i)) *
        MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (w549477 p).subtype) x (P' i) ∧
      ∀ i, ‖((MvPolynomial.constantCoeff (P' i) : w549477 p) : PadicAlgCl p) -
        ((P.coeff (Finsupp.single i 1) : w549477 p) : PadicAlgCl p)‖ < 1 := by
  induction P using MvPolynomial.induction_on with
  | C t =>
    refine ⟨0, by simp, fun i => ?_⟩
    have : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single i 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [MvPolynomial.coeff_C, this]
  | add P Q hP hQ =>
    obtain ⟨P', h1, h2⟩ := hP
    obtain ⟨Q', h3, h4⟩ := hQ
    refine ⟨P' + Q', ?_, fun i => ?_⟩
    · simp only [MvPolynomial.eval₂_add, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib,
        ← h1, ← h3]
      ring
    · refine lt_of_le_of_lt (le_of_eq (congrArg norm ?_))
        ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h2 i) (h4 i)))
      simp only [Pi.add_apply, map_add, MvPolynomial.coeff_add, Subring.coe_add]
      ring
  | mul_X P n hP =>
    obtain ⟨P', h1, h2⟩ := hP
    have w573381 := w844002 p q hq P
    have w944894 : MvPolynomial.eval₂ (w549477 p).subtype q P ∈ w549477 p := by
      have h2 : ‖((MvPolynomial.constantCoeff P : w549477 p) : PadicAlgCl p)‖ ≤ 1 :=
        (MvPolynomial.constantCoeff P).2
      have h3 := IsUltrametricDist.norm_add_le_max
        (MvPolynomial.eval₂ (w549477 p).subtype q P -
          ((MvPolynomial.constantCoeff P : w549477 p) : PadicAlgCl p))
        ((MvPolynomial.constantCoeff P : w549477 p) : PadicAlgCl p)
      rw [sub_add_cancel] at h3
      exact h3.trans (max_le w573381.le h2)
    refine ⟨fun i => P' i * MvPolynomial.X n +
      if i = n then MvPolynomial.C ⟨_, w944894⟩ else 0, ?_, fun i => ?_⟩
    · rw [Fin.sum_univ_three] at h1 ⊢
      fin_cases n
      · simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_add]
        linear_combination (x 0) * h1
      · simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_add]
        linear_combination (x 1) * h1
      · simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_add]
        linear_combination (x 2) * h1
    · by_cases w660186 : i = n
      · subst w660186
        have hm : Finsupp.single i 1 = 0 + Finsupp.single i 1 := (zero_add _).symm
        rw [hm, MvPolynomial.coeff_mul_X, ← MvPolynomial.constantCoeff_eq]
        simpa using w573381
      · have hn : n ∉ (Finsupp.single i 1).support := by
          simp [Ne.symm w660186]
        simp [MvPolynomial.coeff_mul_X', w660186, Ne.symm w660186]

theorem w526661 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (x : Fin 3 → F) (hc : ∀ t, v (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (hx : ∀ i, v (x i) ≤ 1) (P : MvPolynomial (Fin 3) (w549477 p)) :
    v (MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (w549477 p).subtype) x P) ≤
      1 := by
  induction P using MvPolynomial.induction_on with
  | C t => simpa using hc t
  | add P Q hP hQ => rw [MvPolynomial.eval₂_add]; exact (v.map_add _ _).trans (max_le hP hQ)
  | mul_X P n hP =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul]
    exact mul_le_one' hP (hx n)

theorem w649751 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1)
    (hc : ∀ t, v (algebraMap (PadicAlgCl p) F t) ≤ 1) (hx : ∀ i, v (x i) ≤ 1)
    (hxq : ∀ i, v (x i - algebraMap (PadicAlgCl p) F (q i)) < 1)
    (P : MvPolynomial (Fin 3) (w549477 p)) :
    v (MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (w549477 p).subtype) x P -
      algebraMap (PadicAlgCl p) F (MvPolynomial.eval₂ (w549477 p).subtype q P)) < 1 := by
  obtain ⟨P', h1, -⟩ := w616437 p x q hq P
  have ht : ∀ i, v ((x i - algebraMap (PadicAlgCl p) F (q i)) *
      MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (w549477 p).subtype) x (P' i))
      < 1 := fun i => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (w526661 p v x hc hx (P' i))) (hxq i)
  rw [h1, Fin.sum_univ_three]
  exact lt_of_le_of_lt (v.map_add _ _)
    (max_lt (lt_of_le_of_lt (v.map_add _ _) (max_lt (ht 0) (ht 1))) (ht 2))

theorem w211886 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1)
    (hc : ∀ t, v (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (h1 : ∀ t, t ≠ 0 → v (algebraMap (PadicAlgCl p) F t) = 1) (hx : ∀ i, v (x i) ≤ 1)
    (hxq : ∀ i, v (x i - algebraMap (PadicAlgCl p) F (q i)) < 1)
    (P : MvPolynomial (Fin 3) (w549477 p))
    (hP : ‖((MvPolynomial.constantCoeff P : w549477 p) : PadicAlgCl p)‖ = 1) :
    v (MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (w549477 p).subtype) x P) =
      1 := by
  have w573381 := w844002 p q hq P
  have w713276 : MvPolynomial.eval₂ (w549477 p).subtype q P ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, hP] at w573381
    exact lt_irrefl _ w573381
  have hr := w649751 p v x q hq hc hx hxq P
  rw [← h1 _ w713276] at hr
  rw [← h1 _ w713276, ← sub_add_cancel
    (MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (w549477 p).subtype) x P)
    (algebraMap (PadicAlgCl p) F (MvPolynomial.eval₂ (w549477 p).subtype q P))]
  exact Valuation.map_add_eq_of_lt_right v hr

theorem w666547 (p : ℕ) [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    ∃ A' : MvPolynomial (Fin 3) (w549477 p),
      MvPolynomial.map (w549477 p).subtype A' = A := by
  have : A ∈ Set.range (MvPolynomial.map (w549477 p).subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hy
    exact ⟨⟨_, hA m⟩, rfl⟩
  exact this

theorem w072107 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) (N B : MvPolynomial (Fin 3) (w549477 p))
    (hB : ‖((MvPolynomial.constantCoeff B : w549477 p) : PadicAlgCl p)‖ = 1) :
    MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (w549477 p).subtype)
        ![z, algebraMap (PadicAlgCl p) F c / z, η] N /
      MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (w549477 p).subtype)
        ![z, algebraMap (PadicAlgCl p) F c / z, η] B ∈ v807956 z c η := by
  refine ⟨MvPolynomial.map (w549477 p).subtype N, MvPolynomial.map (w549477 p).subtype B,
    fun m => ?_, fun m => ?_, ?_, ?_⟩
  · rw [MvPolynomial.coeff_map]; exact (N.coeff m).2
  · rw [MvPolynomial.coeff_map]; exact (B.coeff m).2
  · rw [MvPolynomial.coeff_map, ← MvPolynomial.constantCoeff_eq]; exact hB
  · simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]

theorem w053607 {F : Type} [Field F] (w849025 b X Y W w160042 A1 A2 w042989 w459039 w367924 m g : F) (hb : b ≠ 0)
    (hX : X ≠ 0) (hF : 1 - w367924 ≠ 0) (hA : w849025 = X * w160042 + Y * A1 + W * A2)
    (hW : W = X * w042989 + Y * w459039 + W * w367924) (w508645 : m * Y = g * X) :
    w849025 / b * m / X = (m * w160042 * (1 - w367924) + g * A1 * (1 - w367924) + A2 * (m * w042989 + g * w459039)) /
      (b * (1 - w367924)) := by
  rw [div_mul_eq_mul_div, div_div, div_eq_div_iff (mul_ne_zero hb hX) (mul_ne_zero hb hF)]
  linear_combination (b * (1 - w367924) * m) * hA + (b * m * A2) * hW +
    (b * ((1 - w367924) * A1 + A2 * w459039)) * w508645

theorem w082765 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η)
    (hs : s ∈ v807956 z c η) {a : PadicAlgCl p} (ha : w231743 c a) (h0 : H.u a s < 1) :
    s * (if c = 0 then 1 else z) / (z - algebraMap (PadicAlgCl p) F a) ∈ v807956 z c η := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hs
  obtain ⟨A', rfl⟩ := w666547 p A hA
  obtain ⟨B', rfl⟩ := w666547 p B hB
  obtain ⟨Φ', rfl⟩ := w666547 p Φ hE.int
  obtain ⟨e, he, w219420⟩ := hF.value a ha
  have w618899 := H.place a ha
  have w432456 := hE.root
  have w313712 := hE.one
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at h0 w432456 ⊢
  rw [MvPolynomial.coeff_map, ← MvPolynomial.constantCoeff_eq] at hB0
  rw [MvPolynomial.coeff_map] at w313712
  change ‖((MvPolynomial.constantCoeff B' : w549477 p) : PadicAlgCl p)‖ = 1 at hB0
  change ‖((Φ'.coeff (Finsupp.single 2 1) : w549477 p) : PadicAlgCl p)‖ < 1 at w313712
  set x : Fin 3 → F := ![z, algebraMap (PadicAlgCl p) F c / z, η] with hx
  set u := H.u a with hu
  have hu1 : ∀ t : PadicAlgCl p, t ≠ 0 → u (algebraMap (PadicAlgCl p) F t) = 1 := fun t ht =>
    w957589 ((Valuation.ne_zero_iff u).mpr ((_root_.map_ne_zero _).mpr ht)) (w618899.1.1 _)
      (w618899.1.2 t)
  have huc : ∀ t : PadicAlgCl p, u (algebraMap (PadicAlgCl p) F t) ≤ 1 := fun t => by
    by_cases ht : t = 0
    · simp [ht]
    · exact (hu1 t ht).le
  have w260390 : z - algebraMap (PadicAlgCl p) F a ≠ 0 := by
    intro h
    have h1 := w618899.2
    rw [h, map_zero] at h1
    simp [w875373] at h1
  have hza : u (z - algebraMap (PadicAlgCl p) F a) < 1 := by
    have h1 := w618899.2
    exact w154107 ((Valuation.ne_zero_iff u).mpr w260390) (w618899.1.1 _) (by rw [h1]; norm_num)
  have hca : ‖c / a‖ < 1 := by
    rcases ha.2 with h | h
    · simp [h]
    · have ha0 : a ≠ 0 := by
        rintro rfl
        rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
      rw [norm_div, div_lt_one (norm_pos_iff.mpr ha0)]
      exact h
  set q : Fin 3 → PadicAlgCl p := ![a, c / a, e] with w146431
  have hq : ∀ i, ‖q i‖ < 1 := by
    intro i
    fin_cases i
    · exact ha.1
    · exact hca
    · exact he
  have w922698 : c ≠ 0 → u z = 1 ∧ z ≠ 0 ∧ a ≠ 0 := by
    intro hc
    have ha0 : a ≠ 0 := by
      rintro rfl
      rcases ha.2 with h | h
      · exact hc h
      · rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
    have w769121 : u z = 1 := by
      rw [← hu1 a ha0, ← sub_add_cancel z (algebraMap (PadicAlgCl p) F a)]
      exact Valuation.map_add_eq_of_lt_right u (by rw [hu1 a ha0]; exact hza)
    refine ⟨w769121, fun h => ?_, ha0⟩
    rw [h, map_zero] at w769121
    exact zero_ne_one w769121
  have hy1 : u (algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (c / a)) < 1 := by
    by_cases hc : c = 0
    · simp [hc]
    · obtain ⟨w769121, w333658, ha0⟩ := w922698 hc
      have hia : algebraMap (PadicAlgCl p) F a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
      have h2 : algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (c / a) =
          -(algebraMap (PadicAlgCl p) F (c / a)) * (z - algebraMap (PadicAlgCl p) F a) / z := by
        rw [map_div₀]
        field_simp
        ring
      rw [h2, map_div₀, map_mul, Valuation.map_neg, hu1 _ (div_ne_zero hc ha0), w769121]
      simpa using hza
  have hxq : ∀ i, u (x i - algebraMap (PadicAlgCl p) F (q i)) < 1 := by
    intro i
    fin_cases i
    · exact hza
    · exact hy1
    · exact w219420
  have w984379 : ∀ i, u (x i) ≤ 1 := by
    intro i
    rw [← sub_add_cancel (x i) (algebraMap (PadicAlgCl p) F (q i))]
    exact (u.map_add _ _).trans (max_le (hxq i).le (huc _))
  have w955620 := w211886 p u x q hq huc hu1 w984379 hxq B' hB0
  have w068587 : MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (w549477 p).subtype)
      x B' ≠ 0 := by
    intro h
    rw [h, map_zero] at w955620
    exact zero_ne_one w955620
  have w020695 : u (MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (w549477 p).subtype)
      x A') < 1 := by
    rw [map_div₀, w955620, div_one] at h0
    exact h0
  have w671926 : MvPolynomial.eval₂ (w549477 p).subtype q A' = 0 := by
    by_contra w713276
    have hr := w649751 p u x q hq huc w984379 hxq A'
    have h2 := u.map_sub
      (MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (w549477 p).subtype) x A')
      (MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (w549477 p).subtype) x A' -
        algebraMap (PadicAlgCl p) F (MvPolynomial.eval₂ (w549477 p).subtype q A'))
    rw [sub_sub_cancel, hu1 _ w713276] at h2
    exact lt_irrefl _ (h2.trans_lt (max_lt w020695 hr))
  have hx0 : x 0 = z := rfl
  have hx1 : x 1 = algebraMap (PadicAlgCl p) F c / z := rfl
  have hx2 : x 2 = η := rfl
  have w190203 : q 0 = a := rfl
  have w094685 : q 1 = c / a := rfl
  have w423175 : q 2 = e := rfl
  obtain ⟨A'', w872062, -⟩ := w616437 p x q hq A'
  rw [w671926, map_zero, sub_zero, Fin.sum_univ_three, hx0, hx1, hx2, w190203, w094685, w423175] at w872062
  obtain ⟨F', hF', hFc⟩ := w616437 p x q hq Φ'
  have w939922 : MvPolynomial.eval₂ (w549477 p).subtype q Φ' = e := by
    have hr := w649751 p u x q hq huc w984379 hxq Φ'
    rw [← w432456] at hr
    by_contra w713276
    have h2 := u.map_sub (η - algebraMap (PadicAlgCl p) F e)
      (η - algebraMap (PadicAlgCl p) F (MvPolynomial.eval₂ (w549477 p).subtype q Φ'))
    rw [sub_sub_sub_cancel_left, ← map_sub, hu1 _ (sub_ne_zero.mpr w713276)] at h2
    exact lt_irrefl _ (h2.trans_lt (max_lt w219420 hr))
  rw [w939922, ← w432456, Fin.sum_univ_three, hx0, hx1, hx2, w190203, w094685, w423175] at hF'
  have w009678 : ‖((MvPolynomial.constantCoeff (F' 2) : w549477 p) : PadicAlgCl p)‖ < 1 := by
    have h3 := IsUltrametricDist.norm_add_le_max
      (((MvPolynomial.constantCoeff (F' 2) : w549477 p) : PadicAlgCl p) -
        ((Φ'.coeff (Finsupp.single 2 1) : w549477 p) : PadicAlgCl p))
      ((Φ'.coeff (Finsupp.single 2 1) : w549477 p) : PadicAlgCl p)
    rw [sub_add_cancel] at h3
    exact h3.trans_lt (max_lt (hFc 2) w313712)
  have hD1 : ‖((MvPolynomial.constantCoeff (1 - F' 2) : w549477 p) : PadicAlgCl p)‖ = 1 := by
    have h3 : ‖(1 : PadicAlgCl p) + -((MvPolynomial.constantCoeff (F' 2) : w549477 p) :
        PadicAlgCl p)‖ = max ‖(1 : PadicAlgCl p)‖
          ‖-((MvPolynomial.constantCoeff (F' 2) : w549477 p) : PadicAlgCl p)‖ :=
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, norm_one]; exact w009678.ne')
    rw [norm_neg, norm_one, max_eq_left w009678.le] at h3
    rw [← h3]
    congr 1
    simp [sub_eq_add_neg]
  have w716333 := w211886 p u x q hq huc hu1 w984379 hxq (1 - F' 2) hD1
  have w301171 : 1 - MvPolynomial.eval₂ ((algebraMap (PadicAlgCl p) F).comp (w549477 p).subtype)
      x (F' 2) ≠ 0 := by
    intro h
    rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_one, h, map_zero] at w716333
    exact zero_ne_one w716333
  have w065424 : ‖((MvPolynomial.constantCoeff (B' * (1 - F' 2)) : w549477 p) : PadicAlgCl p)‖ =
      1 := by
    rw [map_mul, MulMemClass.coe_mul, norm_mul, hB0, hD1, one_mul]
  by_cases hc : c = 0
  · rw [if_pos hc, w053607 _ _ _ _ _ _ _ _ _ _ _ 1 0 w068587 w260390 w301171 w872062 hF' (by simp [hc])]
    convert w072107 p z η c (A'' 0 * (1 - F' 2) + A'' 2 * F' 0) (B' * (1 - F' 2)) w065424 using 1
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub,
      MvPolynomial.eval₂_one]
    ring
  · obtain ⟨-, w333658, ha0⟩ := w922698 hc
    have hia : algebraMap (PadicAlgCl p) F a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
    have w508645 : z * (algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (c / a)) =
        algebraMap (PadicAlgCl p) F (-(c / a)) * (z - algebraMap (PadicAlgCl p) F a) := by
      rw [map_neg, map_div₀]
      field_simp
      ring
    have hγ : -(c / a) ∈ w549477 p := by
      rw [w033538, norm_neg]
      exact hca.le
    rw [if_neg hc, w053607 _ _ _ _ _ _ _ _ _ _ _ z _ w068587 w260390 w301171 w872062 hF' w508645]
    convert w072107 p z η c (MvPolynomial.X 0 * A'' 0 * (1 - F' 2) +
      MvPolynomial.C ⟨_, hγ⟩ * A'' 1 * (1 - F' 2) +
      A'' 2 * (MvPolynomial.X 0 * F' 0 + MvPolynomial.C ⟨_, hγ⟩ * F' 1)) (B' * (1 - F' 2)) w065424
      using 1
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub,
      MvPolynomial.eval₂_one, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C, RingHom.comp_apply,
      Subring.coe_subtype]
    rfl

theorem w337768 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) : (1 : F) ∈ v807956 z c η := by
  refine ⟨1, 1, ?_, ?_, ?_, ?_⟩
  · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  · simp
  · simp

theorem w357205 (p : ℕ) [Fact p.Prime] (r : PadicAlgCl p) (hr : ‖r‖ ≤ 1) (i : Fin 3) :
    (∀ m, ‖(1 - MvPolynomial.C r * MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖
      ≤ 1) ∧
    ‖(1 - MvPolynomial.C r * MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff 0‖
      = 1 := by
  have h0 : (Finsupp.single i 1 : Fin 3 →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  refine ⟨fun m => ?_, ?_⟩
  · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X]
    split_ifs with h1 h2 h2
    · exact absurd (h2.trans h1.symm) h0
    · simp
    · simpa using hr
    · simp
  · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X]
    simp [h0]

theorem w448482 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) (r : PadicAlgCl p) (hr : ‖r‖ ≤ 1) (i : Fin 3) (x : F)
    (hx : x = ![z, algebraMap (PadicAlgCl p) F c / z, η] i) :
    1 - algebraMap (PadicAlgCl p) F r * x ∈ v807956 z c η ∧
      (1 - algebraMap (PadicAlgCl p) F r * x)⁻¹ ∈ v807956 z c η := by
  obtain ⟨hA, hB⟩ := w357205 p r hr i
  have w313712 : ∀ m, ‖(1 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
    intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  have w000881 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
      (1 - MvPolynomial.C r * MvPolynomial.X i) = 1 - algebraMap (PadicAlgCl p) F r * x := by
    rw [hx]; simp
  refine ⟨⟨_, 1, hA, w313712, by simp, ?_⟩, ⟨1, _, w313712, hA, hB, ?_⟩⟩
  · rw [w000881]; simp
  · rw [w000881]; simp

theorem w603019 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c : PadicAlgCl p} {g h : F}
    (hg : ∃ (ν : PadicAlgCl p) (m : ℕ), ν ≠ 0 ∧ (c = 0 → m = 0) ∧
      g / (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ v807956 z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m / g ∈ v807956 z c η)
    (hh : ∃ (ν : PadicAlgCl p) (m : ℕ), ν ≠ 0 ∧ (c = 0 → m = 0) ∧
      h / (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ v807956 z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m / h ∈ v807956 z c η) :
    ∃ (ν : PadicAlgCl p) (m : ℕ), ν ≠ 0 ∧ (c = 0 → m = 0) ∧
      g * h / (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ v807956 z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m / (g * h) ∈ v807956 z c η := by
  obtain ⟨w450665, m1, h1, hm1, a1, w747348⟩ := hg
  obtain ⟨w948310, w066881, h2, w304552, a2, w583709⟩ := hh
  refine ⟨w450665 * w948310, m1 + w066881, mul_ne_zero h1 h2, fun hc => by simp [hm1 hc, w304552 hc], ?_, ?_⟩
  · have e : g * h / (algebraMap (PadicAlgCl p) F (w450665 * w948310) * z ^ (m1 + w066881)) =
        g / (algebraMap (PadicAlgCl p) F w450665 * z ^ m1) *
          (h / (algebraMap (PadicAlgCl p) F w948310 * z ^ w066881)) := by
      rw [map_mul, pow_add, div_mul_div_comm]; ring
    rw [e]; exact w072307 p a1 a2
  · have e : algebraMap (PadicAlgCl p) F (w450665 * w948310) * z ^ (m1 + w066881) / (g * h) =
        algebraMap (PadicAlgCl p) F w450665 * z ^ m1 / g *
          (algebraMap (PadicAlgCl p) F w948310 * z ^ w066881 / h) := by
      rw [map_mul, pow_add, div_mul_div_comm]; ring
    rw [e]; exact w072307 p w747348 w583709

theorem w948009 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) {κ : PadicAlgCl p} (hκ : κ ≠ 0) :
    ∃ (ν : PadicAlgCl p) (m : ℕ), ν ≠ 0 ∧ (c = 0 → m = 0) ∧
      algebraMap (PadicAlgCl p) F κ / (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ v807956 z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m / algebraMap (PadicAlgCl p) F κ ∈ v807956 z c η := by
  have h : algebraMap (PadicAlgCl p) F κ ≠ 0 := by simpa using hκ
  refine ⟨κ, 0, hκ, fun _ => rfl, ?_, ?_⟩
  · rw [pow_zero, mul_one, div_self h]; exact w337768 p z η c
  · rw [pow_zero, mul_one, div_self h]; exact w337768 p z η c

theorem w286151 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c : PadicAlgCl p} (hz : z ≠ 0) {b : PadicAlgCl p} (hb : ¬ w231743 c b) :
    ∃ (ν : PadicAlgCl p) (m : ℕ), ν ≠ 0 ∧ (c = 0 → m = 0) ∧
      (z - algebraMap (PadicAlgCl p) F b) / (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ v807956 z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m / (z - algebraMap (PadicAlgCl p) F b) ∈
        v807956 z c η := by
  by_cases h1 : 1 ≤ ‖b‖
  · have w055743 : b ≠ 0 := by rintro rfl; norm_num at h1
    have hι : algebraMap (PadicAlgCl p) F b ≠ 0 := by simpa using w055743
    have hr : ‖b⁻¹‖ ≤ 1 := by   rw [norm_inv]; exact inv_le_one_of_one_le₀ h1
    obtain ⟨u1, w780697⟩ := w448482 p z η c b⁻¹ hr 0 z rfl
    have e : (z - algebraMap    (PadicAlgCl p) F b) / (algebraMap (PadicAlgCl p) F (-b) * z ^ 0) =
        1 - algebraMap (PadicAlgCl p) F b⁻¹ * z := by
      rw [map_neg, pow_zero,    mul_one, map_inv₀]; field_simp; ring
    refine ⟨-b, 0, neg_ne_zero.mpr w055743, fun _ => rfl, ?_, ?_⟩
    · rw [e]; exact u1
    · rw [← inv_div, e]; exact  w780697
  · have hlt : ‖b‖ < 1 := not_le.mp h1
    have hc : c ≠ 0 ∧ ‖b‖ ≤ ‖c‖ := by
      unfold w231743 at hb; push Not at hb; exact hb hlt
    have w621878 : 0 < ‖c‖ := norm_pos_iff.mpr hc.1
    have w839050 : algebraMap (PadicAlgCl p) F c ≠ 0 := by simpa using hc.1
    have hr : ‖b / c‖ ≤ 1 := by rw [norm_div]; exact (div_le_one w621878).mpr hc.2
    obtain ⟨u1, w780697⟩ := w448482 p z η c (b / c) hr 1
      (algebraMap (PadicAlgCl p) F c / z) rfl
    have e : (z - algebraMap (PadicAlgCl p) F b) / (algebraMap (PadicAlgCl p) F 1 * z ^ 1) =
        1 - algebraMap (PadicAlgCl p) F (b / c) * (algebraMap (PadicAlgCl p) F c / z) := by
      rw [map_one, one_mul, pow_one, map_div₀]; field_simp
    refine ⟨1, 1, one_ne_zero, fun h => absurd h hc.1, ?_, ?_⟩
    · rw [e]; exact u1
    · rw [← inv_div, e]; exact w780697

theorem w802956 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c : PadicAlgCl p} (hz : z ≠ 0) (s : Multiset (PadicAlgCl p))
    (hs : ∀ b ∈ s, ¬ w231743 c b) :
    ∃ (ν : PadicAlgCl p) (m : ℕ), ν ≠ 0 ∧ (c = 0 → m = 0) ∧
      (s.map fun b => z - algebraMap (PadicAlgCl p) F b).prod /
        (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ v807956 z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m /
        (s.map fun b => z - algebraMap (PadicAlgCl p) F b).prod ∈ v807956 z c η := by
  induction s using Multiset.induction_on with
  | empty =>
    simpa using w948009 p z η c (κ := 1) one_ne_zero
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact w603019 p (w286151 p hz (hs b (Multiset.mem_cons_self b s)))
      (ih fun b' hb' => hs b' (Multiset.mem_cons_of_mem hb'))

theorem w556386 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c : PadicAlgCl p} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ)
    {Q : (PadicAlgCl p)[X]} (hQ : Q ≠ 0) (hr : ∀ a, w231743 c a → Q.eval a ≠ 0) :
    ∃ (ν : PadicAlgCl p) (m : ℕ), ν ≠ 0 ∧ (c = 0 → m = 0) ∧
      aeval z Q / (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ v807956 z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m / aeval z Q ∈ v807956 z c η := by
  have hz : z ≠ 0 := by
    intro h; apply hE.free; exact ⟨X, X_ne_zero, by simp [h]⟩
  have hroots : ∀ b ∈ Q.roots, ¬ w231743 c b := fun b hb w660186 =>
    hr b w660186 ((mem_roots hQ).mp hb)
  have w137746 := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := Q))
  have ev : aeval z Q = algebraMap (PadicAlgCl p) F Q.leadingCoeff *
      (Q.roots.map fun b => z - algebraMap (PadicAlgCl p) F b).prod := by
    conv_lhs => rw [← w137746]
    rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2; apply Multiset.map_congr rfl; intro b _; simp
  rw [ev]
  exact w603019 p (w948009 p z η c (leadingCoeff_ne_zero.mpr hQ))
    (w802956 p hz Q.roots hroots)

theorem w619247 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) : algebraMap (PadicAlgCl p) F c / z ∈ v807956 z c η := by
  refine ⟨MvPolynomial.X 1, 1, ?_, ?_, ?_, ?_⟩
  · intro m; rw [MvPolynomial.coeff_X]; split_ifs <;> simp
  · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  · simp
  · simp

theorem w366878 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η t : F} {c : PadicAlgCl p} (ht : t ∈ v807956 z c η) (n : ℕ) : t ^ n ∈ v807956 z c η := by
  induction n with
  | zero =>
    refine ⟨1, 1, ?_, ?_, ?_, ?_⟩
    · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
    · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
    · simp
    · simp
  | succ n ih => rw [pow_succ]; exact w072307 p ih ht

theorem w515125 (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) (H : v930451 D z c)
    (hcont : ∀ (t : F) (μ : PadicAlgCl p), t ∈ v807956 z c η → μ ≠ 0 →
      (∀ a ρ, w668408 c a ρ → H.v a ρ t ≤ H.v a ρ (algebraMap (PadicAlgCl p) F μ)) →
      t / algebraMap (PadicAlgCl p) F μ ∈ v807956 z c η)
    (hs : s ∈ v807956 z c η) {ν : PadicAlgCl p} (hν : ν ≠ 0) {k : ℕ} (hk : c = 0 → k = 0)
    (w573381 : ∀ a ρ, w668408 c a ρ → H.v a ρ s ≤ H.v a ρ (algebraMap (PadicAlgCl p) F ν * z ^ k)) :
    s / (algebraMap (PadicAlgCl p) F ν * z ^ k) ∈ v807956 z c η := by
  have hz : z ≠ 0 := fun h => X_ne_zero (transcendental_iff.mp hE.free X (by simp [h]))
  by_cases hc : c = 0
  · have w532320 := hk hc
    subst w532320
    simp only [pow_zero, mul_one] at w573381 ⊢
    exact hcont s ν hs hν w573381
  · have w839050 : algebraMap (PadicAlgCl p) F c ≠ 0 := by simpa using hc
    have w194925 : algebraMap (PadicAlgCl p) F ν ≠ 0 := by simpa using hν
    have ht : s * (algebraMap (PadicAlgCl p) F c / z) ^     k ∈ v807956 z c η :=
      w072307 p hs (w366878 p (w619247 p z                  η c) k)
    have hμ : ν * c ^ k ≠ 0 := mul_ne_zero hν (pow_ne_zero  _ hc)
    have key := hcont _ _ ht hμ (fun a ρ hA => by
      have h1 := w573381 a ρ hA
      have w483633 : H.v a ρ z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
      rw [map_mul, map_pow] at h1
      simp only [map_mul, map_pow, map_div₀, div_pow]
      calc H.v a ρ s * (H.v a ρ (algebraMap (PadicAlgCl     p) F c) ^ k / H.v a ρ z ^ k)
          ≤ (H.v a ρ (algebraMap (PadicAlgCl p) F ν) * H.v  a ρ z ^ k) *
            (H.v a ρ (algebraMap (PadicAlgCl p) F c) ^ k    / H.v a ρ z ^ k) :=
            by gcongr
        _ = H.v a ρ (algebraMap (PadicAlgCl p) F ν) *
            H.v a ρ (algebraMap (PadicAlgCl p) F c) ^ k     := by
            rw [mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ w483633)])
    convert key using 1
    rw [map_mul, map_pow, div_pow]
    field_simp


namespace w894449

theorem w749104 (p : ℕ) [Fact p.Prime] (x : PadicAlgCl p) :
    ‖x‖ ^ (minpoly ℚ_[p] x).natDegree = ‖(minpoly ℚ_[p] x).coeff 0‖ := by
  have hn : (minpoly ℚ_[p] x).natDegree ≠ 0 :=
    (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)).ne'
  rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div,
    Real.rpow_inv_natCast_pow (norm_nonneg _) hn]

theorem w141390 (p : ℕ) [Fact p.Prime] (T : Finset (PadicAlgCl p)) :
    ∃ (L : Subfield (PadicAlgCl p)) (ϖ : PadicAlgCl p), ‖ϖ‖ < 1 ∧ (∀ x ∈ T, x ∈ L) ∧
      ∀ x ∈ L, ‖x‖ < 1 → ‖x‖ ≤ ‖ϖ‖ := by
  classical
  set E := IntermediateField.adjoin ℚ_[p] (T : Set (PadicAlgCl p)) with w730890
  have : FiniteDimensional ℚ_[p] E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  set N := Module.finrank ℚ_[p] E with w902749
  have hN : 0 < N := Module.finrank_pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have w362727 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  obtain ⟨ϖ, hϖ⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) hN
  have hpn : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
    rw [Padic.norm_p] at h
    simpa [PadicAlgCl.coe_eq] using h
  have w810732 : ‖ϖ‖ ^ N = (p : ℝ)⁻¹ := by rw [← norm_pow, hϖ, hpn]
  have w783453 : ‖ϖ‖ < 1 := by
    by_contra h
    have h1 : 1 ≤ ‖ϖ‖ ^ N := one_le_pow₀ (not_lt.mp h)
    rw [w810732] at h1
    exact absurd w362727 (not_lt.mpr h1)
  refine ⟨E.toSubfield, ϖ, w783453, fun x hx => ?_, fun x hx hlt => ?_⟩
  · rw [IntermediateField.mem_toSubfield]
    exact IntermediateField.subset_adjoin _ _ hx
  · rw [IntermediateField.mem_toSubfield] at hx
    have hnN : (minpoly ℚ_[p] x).natDegree ≤ N := by
      have h := minpoly.natDegree_le (A := ℚ_[p]) (⟨x, hx⟩ : E)
      rwa [IntermediateField.minpoly_eq] at h
    have hn : (minpoly ℚ_[p] x).natDegree ≠ 0 :=
      (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)).ne'
    have hc : ‖(minpoly ℚ_[p] x).coeff 0‖ < 1 := by
      rw [← w749104 p x]
      exact pow_lt_one₀ (norm_nonneg _) hlt hn
    have hcp : ‖(minpoly ℚ_[p] x).coeff 0‖ ≤ (p : ℝ)⁻¹ := by
      have h := (Padic.norm_le_pow_iff_norm_lt_pow_add_one ((minpoly ℚ_[p] x).coeff 0) (-1)).mpr
        (by simpa using hc)
      simpa using h
    have hle : ‖x‖ ^ N ≤ ‖ϖ‖ ^ N := by
      calc ‖x‖ ^ N ≤ ‖x‖ ^ (minpoly ℚ_[p] x).natDegree :=
            pow_le_pow_of_le_one (norm_nonneg _) hlt.le hnN
        _ = ‖(minpoly ℚ_[p] x).coeff 0‖ := w749104 p x
        _ ≤ ‖ϖ‖ ^ N := w810732 ▸ hcp
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hN.ne').mp hle

theorem w639971 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  simp

theorem w165698 (p : ℕ) [Fact p.Prime] {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ ρ : PadicAlgCl p, a < ‖ρ‖ ∧ ‖ρ‖ < b := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hb : 0 < b := lt_of_le_of_lt ha hab
  obtain ⟨c, hac, hc0, hcb⟩ : ∃ c : ℝ, a ≤ c ∧ 0 < c ∧ c < b :=
    ⟨max a (b / 2), le_max_left _ _, lt_max_of_lt_right (by linarith), max_lt hab (by linarith)⟩
  have hr : 1 < b / c := (one_lt_div hc0).2 hcb
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (p : ℝ) hr
  have w595136 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      rw [pow_zero] at hN
      linarith
    · exact h
  obtain ⟨ρ₀, w150613⟩ := IsAlgClosed.exists_pow_nat_eq ((p : PadicAlgCl p)⁻¹) w595136
  have w328037 : ‖ρ₀‖ ^ N = p := by
    rw [← norm_pow, w150613, norm_inv, w639971, inv_inv]
  have hy1 : 1 < ‖ρ₀‖ := by
    by_contra h
    rw [not_lt] at h
    have : ‖ρ₀‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg _) h
    linarith
  have hyr : ‖ρ₀‖ < b / c := by
    by_contra h
    rw [not_lt] at h
    have : (b / c) ^ N ≤ ‖ρ₀‖ ^ N := pow_le_pow_left₀ (by positivity) h N
    linarith
  have w924030 : c * ‖ρ₀‖ < b := by
    rw [lt_div_iff₀ hc0] at hyr
    linarith
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hb hy1
  have h1 : ‖ρ₀‖ ^ (n + 1) = ‖ρ₀‖ ^ n * ‖ρ₀‖ := zpow_add_one₀ (by linarith) n
  refine ⟨ρ₀ ^ n, ?_, ?_⟩
  · rw [norm_zpow]
    by_contra h
    rw [not_lt] at h
    have : ‖ρ₀‖ ^ n * ‖ρ₀‖ ≤ c * ‖ρ₀‖ :=
      mul_le_mul_of_nonneg_right (h.trans hac) (by linarith)
    linarith
  · rw [norm_zpow]
    exact hn1

theorem w087045 (γ : Γ) (h0 : γ ≠ 0) (w088828 : w875373 γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex (w553964 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have h1 : w875373 (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by simp [w875373]
  have h2 : w553964 (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 := by simp [w553964]
  rw [h1, neg_eq_zero] at w088828
  rw [h2, ← w088828]
  simp

theorem w541858 (r s : ℝ) :
    ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤
      ((Multiplicative.ofAdd (toLex (s, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ r ≤ s := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩

theorem w416123 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c)
    (a ρ t : PadicAlgCl p) (ht : t ≠ 0) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) =
      ((Multiplicative.ofAdd (toLex (Real.log ‖t‖, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  have h0 : H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr ht)
  rw [w087045 _ h0 (H.real a ρ _), H.norm]

theorem w711990 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c) :
    (∀ (a ρ s t : PadicAlgCl p), H.v a ρ (algebraMap (PadicAlgCl p) F s) ≤ H.v a ρ (algebraMap (PadicAlgCl p) F t) ↔
      ‖s‖ ≤ ‖t‖) ∧
    (∀ (a ρ : PadicAlgCl p) (g : F), g ≠ 0 →
      ∃ x : PadicAlgCl p, x ≠ 0 ∧ H.v a ρ (algebraMap (PadicAlgCl p) F x) < H.v a ρ g) ∧
    ∀ ρ : PadicAlgCl p, w668408 c 0 ρ → H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ρ s t
    by_cases hs : s = 0
    · subst hs
      simp
    by_cases ht : t = 0
    · subst ht
      have h0 : H.v a ρ (algebraMap (PadicAlgCl p) F s) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr hs)
      rw [map_zero, map_zero, norm_zero]
      constructor
      · intro h
        exact absurd (le_zero_iff.mp h) h0
      · intro h
        exact absurd (norm_le_zero_iff.mp h) hs
    rw [w416123 p H a ρ s hs, w416123 p H a ρ t ht, w541858,
      Real.log_le_log_iff (norm_pos_iff.mpr hs) (norm_pos_iff.mpr ht)]
  · intro a ρ g hg
    have h0 : H.v a ρ g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    obtain ⟨x, hx0, hx⟩ := NormedField.exists_norm_lt (PadicAlgCl p) (Real.exp_pos (w553964 (H.v a ρ g)))
    have hx' : x ≠ 0 := norm_pos_iff.mp hx0
    refine ⟨x, hx', ?_⟩
    rw [w416123 p H a ρ x hx', w087045 _ h0 (H.real a ρ g)]
    refine lt_of_le_of_ne ((w541858 _ _).mpr ?_) ?_
    · exact ((Real.log_lt_iff_lt_exp hx0).mpr hx).le
    · intro h
      have h' := WithZero.coe_injective h
      have h'' := congrArg (fun m => (ofLex (Multiplicative.toAdd m)).1) h'
      simp only [toAdd_ofAdd, ofLex_toLex] at h''
      exact absurd h'' ((Real.log_lt_iff_lt_exp hx0).mpr hx).ne
  · intro ρ hA
    have hρ : ρ ≠ 0 := hA.2.1
    have w694965 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
      (map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr hρ
    have key := H.w290733 0 ρ hA (C ρ * X)
    have hz : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
        (C ρ * X) = z := by
      simp only [map_mul, aeval_C, aeval_X, map_zero, sub_zero]
      exact mul_div_cancel₀ z w694965
    rw [hz, Polynomial.support_C_mul_X hρ, Finset.sup_singleton, Polynomial.coeff_C_mul_X] at key
    simpa using key

theorem w382176 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η) {a ρ : PadicAlgCl p} (hA : w668408 c a ρ) :
    (∀ (P : MvPolynomial (Fin 3) (PadicAlgCl p)) (e : PadicAlgCl p), (∀ m, ‖P.coeff m‖ ≤ ‖e‖) →
      H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] P) ≤ H.v a ρ (algebraMap (PadicAlgCl p) F e)) ∧
    ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖P.coeff m‖ ≤ 1) → ‖P.coeff 0‖ = 1 →
      H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] P) = 1 := by
  classical
  obtain ⟨w303792, -, -⟩ := w711990 p H
  have hA' := hA
  obtain ⟨hIn, w401770, w653026, w626734⟩ := hA'
  set v := H.v a ρ with w826706
  set ι := algebraMap (PadicAlgCl p) F with w517149
  have hle : ∀ s t : PadicAlgCl p, ‖s‖ ≤ ‖t‖ → v (ι s) ≤ v (ι t) :=
    fun s t h => (w303792 a ρ s t).mpr h
  have hlt : ∀ s t : PadicAlgCl p, ‖s‖ < ‖t‖ → v (ι s) < v (ι t) := fun s t h =>
    not_le.mp fun h' => (not_le.mpr h) ((w303792 a ρ t s).mp h')
  have w399561 : ∀ s : PadicAlgCl p, ‖s‖ ≤ 1 → v (ι s) ≤ 1 := by
    intro s h
    have := hle s 1 (by simpa using h)
    simpa using this
  have w242314 : ∀ s : PadicAlgCl p, ‖s‖ < 1 → v (ι s) < 1 := by
    intro s h
    have := hlt s 1 (by simpa using h)
    simpa using this
  have w350689 : ‖a‖ < 1 := by
    rcases hIn with h | h
    · exact h.1
    · simp [h]
  have w277175 : ι ρ ≠ 0 := by simpa [w517149] using w401770
  have w500641 : z = Polynomial.aeval ((z - ι a) / ι ρ)
      (Polynomial.C ρ * Polynomial.X + Polynomial.C a) := by
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    field_simp
    ring
  have w483633 : v z = (Polynomial.C ρ * Polynomial.X + Polynomial.C a).support.sup
      fun n => v (ι ((Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff n)) := by
    conv_lhs => rw [w500641]
    exact H.w290733 a ρ hA _
  have w639332 : ∀ n, ‖(Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff n‖ < 1 := by
    intro n
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    split_ifs with h1 h0 <;> first | omega | simp [w653026, w350689]
  have w922698 : v z < 1 := by
    rw [w483633]
    exact (Finset.sup_lt_iff (by simp)).mpr fun n _ => w242314 _ (w639332 n)
  have w222105 : ∀ n ∈ (Polynomial.C ρ * Polynomial.X + Polynomial.C a).support,
      v (ι ((Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff n)) ≤ v z := by
    intro n hn
    rw [w483633]
    exact Finset.le_sup (f := fun n => v (ι ((Polynomial.C ρ * Polynomial.X +
      Polynomial.C a).coeff n))) hn
  have w486323 : v (ι c) < v z := by
    rcases lt_max_iff.mp w626734 with h | h
    · have ha0 : a ≠ 0 := by
        rintro rfl
        simp at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
      have hc0 : (Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff 0 = a := by
        simp
      refine lt_of_lt_of_le (hlt c a h) ?_
      have := w222105 0 (by rw [Polynomial.mem_support_iff, hc0]; exact ha0)
      rwa [hc0] at this
    · have hc1 : (Polynomial.C ρ * Polynomial.X + Polynomial.C a).coeff 1 = ρ := by
        simp [Polynomial.coeff_C]
      refine lt_of_lt_of_le (hlt c ρ h) ?_
      have := w222105 1 (by rw [Polynomial.mem_support_iff, hc1]; exact w401770)
      rwa [hc1] at this
  have w333658 : z ≠ 0 := by
    intro h
    rw [h, map_zero] at w486323
    exact absurd w486323 (not_lt.mpr zero_le)
  have hcz : v (ι c / z) < 1 := by
    by_contra h
    push Not at h
    have h2 : v (ι c / z) * v z = v (ι c) := by
      rw [← map_mul, div_mul_cancel₀ _ w333658]
    have := le_mul_of_one_le_left' (b := v (ι c / z)) (a := v z) h
    rw [h2] at this
    exact absurd w486323 (not_lt.mpr this)
  have hη : v η < 1 := hF.small a ρ hA
  set x : Fin 3 → F := ![z, ι c / z, η] with w099048
  have hx : ∀ i, v (x i) < 1 := by
    intro i
    fin_cases i
    exacts [w922698, hcz, hη]
  have w731039 : ∀ d : Fin 3 →₀ ℕ, v (∏ i, x i ^ d i) ≤ 1 := by
    intro d
    rw [map_prod]
    exact Finset.prod_le_one fun i _ => by rw [map_pow]; exact pow_le_one' (hx i).le _
  have w230608 : ∀ d : Fin 3 →₀ ℕ, d ≠ 0 → v (∏ i, x i ^ d i) < 1 := by
    intro d hd
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (Finsupp.ext h)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul]
    have h1 : v (x i ^ d i) < 1 := by
      rw [map_pow]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [hk, pow_succ]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' (hx i).le _)) (hx i)
    have h2 : v (∏ j ∈ Finset.univ.erase i, x j ^ d j) ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one fun j _ => by rw [map_pow]; exact pow_le_one' (hx j).le _
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h2) h1
  have heval : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), MvPolynomial.aeval x P =
      ∑ d ∈ P.support, ι (P.coeff d) * ∏ i, x i ^ d i := by
    intro P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine ⟨fun P e hP => ?_, fun P hP h0 => ?_⟩
  · rw [heval]
    apply Valuation.map_sum_le
    intro d _
    rw [map_mul]
    exact le_trans (mul_le_of_le_one_right' (w731039 d)) (hle _ _ (hP d))
  · have hsplit : P = MvPolynomial.C (P.coeff 0) + (P - MvPolynomial.C (P.coeff 0)) := by ring
    have hc0 : v (ι (P.coeff 0)) = 1 := by
      apply le_antisymm (w399561 _ h0.le)
      have := hle 1 (P.coeff 0) (by simp [h0])
      simpa using this
    have w220781 : v (MvPolynomial.aeval x (P - MvPolynomial.C (P.coeff 0))) < 1 := by
      rw [heval]
      apply Valuation.map_sum_lt _ one_ne_zero
      intro d hd
      have w579870 : d ≠ 0 := by
        rintro rfl
        simp at hd
      have hcd : ‖(P - MvPolynomial.C (P.coeff 0)).coeff d‖ ≤ 1 := by
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
        split_ifs with h
        · exact absurd h.symm w579870
        · simpa using hP d
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (w399561 _ hcd)) (w230608 d w579870)
    rw [hsplit, map_add, MvPolynomial.aeval_C, Valuation.map_add_eq_of_lt_left]
    · exact hc0
    · rw [hc0]; exact w220781

theorem w739202 {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {x : R}
    (hx : x ∈ IsLocalRing.maximalIdeal R)
    (hm : IsLocalRing.maximalIdeal R ≤ Ideal.span {x}) {a : R} (ha : a ≠ 0) :
    ∃ (d : ℕ) (b : R), IsUnit b ∧ a = x ^ d * b := by
  have htop : Ideal.span {x} ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {x}) htop
  have hex : ∃ n, a ∉ Ideal.span {x ^ n} := by
    by_contra hcon
    push Not at hcon
    apply ha
    have hmem : a ∈ ⨅ i, Ideal.span {x} ^ i :=
      Ideal.mem_iInf.mpr fun i => by rw [Ideal.span_singleton_pow]; exact hcon i
    rw [hK] at hmem
    exact Ideal.mem_bot.mp hmem
  have hn : a ∉ Ideal.span {x ^ Nat.find hex} := Nat.find_spec hex
  have w143865 : Nat.find hex ≠ 0 := by
    intro h
    apply hn
    rw [h, pow_zero, Ideal.span_singleton_one]
    trivial
  obtain ⟨d, hd⟩ : ∃ d, Nat.find hex = d + 1 := Nat.exists_eq_succ_of_ne_zero w143865
  have hd' : a ∈ Ideal.span {x ^ d} := by
    have w159613 := Nat.find_min hex (show d < Nat.find hex by omega)
    push Not at w159613
    exact w159613
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hd'
  refine ⟨d, b, ?_, by rw [← hb, mul_comm]⟩
  by_contra hbu
  have w367314 : b ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal b).mpr hbu
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hm w367314)
  apply hn
  rw [hd]
  exact Ideal.mem_span_singleton'.mpr ⟨c, by rw [← hb, ← hc, pow_succ]; ring⟩

theorem w895119 (k : Type) [Field k] (Ψ A : MvPolynomial (Fin 3) k) (h0 : Ψ.coeff 0 = 0)
    (h2 : Ψ.coeff (Finsupp.single 2 1) = 0) :
    (∃ h : MvPolynomial (Fin 3) k, h.coeff 0 ≠ 0 ∧
      A * h ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 1}) ∨
    ∃ (d : ℕ) (h g : MvPolynomial (Fin 3) k), h.coeff 0 ≠ 0 ∧ g.coeff 0 ≠ 0 ∧
      A * h - MvPolynomial.X 0 ^ d * g ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 1} := by
  classical
  set I : Ideal (MvPolynomial (Fin 3) k) :=
    Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 1} with w414730
  have w525960 : I ≤ RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := Fin 3)) := by
    rw [w414730, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, ?_⟩ <;> simp [RingHom.mem_ker, MvPolynomial.constantCoeff_eq, h0]
  have hI : ∀ a ∈ I, MvPolynomial.constantCoeff a = 0 := fun a ha => w525960 ha
  let φ : MvPolynomial (Fin 3) k ⧸ I →+* k := Ideal.Quotient.lift I MvPolynomial.constantCoeff hI
  let P := RingHom.ker φ
  have : P.IsPrime := RingHom.ker_isPrime φ
  let f : MvPolynomial (Fin 3) k →+* Localization.AtPrime P :=
    (algebraMap _ _).comp (Ideal.Quotient.mk I)
  have w224487 : ∀ F, Ideal.Quotient.mk I F ∈ P ↔ F.coeff 0 = 0 := by
    intro F
    simp [P, φ, RingHom.mem_ker, MvPolynomial.constantCoeff_eq]
  have hfm : ∀ F, f F ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) ↔ F.coeff 0 = 0 :=
    fun F => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).trans (w224487 F)
  have hf1 : f (MvPolynomial.X 1) = 0 := by
    have w062960 : Ideal.Quotient.mk I (MvPolynomial.X 1) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, w414730]
      exact Ideal.subset_span (by simp)
    simp only [f, RingHom.comp_apply, w062960, map_zero]
  have hf2 : f (MvPolynomial.X 2) = f Ψ := by
    have w062960 : Ideal.Quotient.mk I (MvPolynomial.X 2 - Ψ) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, w414730]
      exact Ideal.subset_span (by simp)
    have h' : f (MvPolynomial.X 2 - Ψ) = 0 := by
      simp only [f, RingHom.comp_apply, w062960, map_zero]
    rwa [map_sub, sub_eq_zero] at h'
  have hΨ : Ψ ∈ Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2 ^ 2} := by
    have key : Ψ ∈ Ideal.span ((fun s => MvPolynomial.monomial s (1 : k)) ''
        {Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 2}) := by
      rw [MvPolynomial.mem_ideal_span_monomial_image]
      intro m hm
      rw [MvPolynomial.mem_support_iff] at hm
      have hm0 : m ≠ 0 := by rintro rfl; exact hm h0
      have w304552 : m ≠ Finsupp.single 2 1 := by rintro rfl; exact hm h2
      by_cases a0 : m 0 = 0
      · by_cases a1 : m 1 = 0
        · refine ⟨Finsupp.single 2 2, by simp, ?_⟩
          have w835561 : m = Finsupp.single 2 (m 2) := by
            ext i
            fin_cases i <;> simp [a0, a1]
          have w183632 : m 2 ≠ 0 := by
            intro h
            apply hm0
            rw [w835561, h, Finsupp.single_zero]
          have hne1 : m 2 ≠ 1 := by
            intro h
            apply w304552
            rw [w835561, h]
          rw [Finsupp.single_le_iff]
          omega
        · refine ⟨Finsupp.single 1 1, by simp, ?_⟩
          rw [Finsupp.single_le_iff]
          omega
      · refine ⟨Finsupp.single 0 1, by simp, ?_⟩
        rw [Finsupp.single_le_iff]
        omega
    convert key using 2
    rw [MvPolynomial.X_pow_eq_monomial]
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl
  obtain ⟨a, z, hz, hza⟩ := Ideal.mem_span_insert.mp hΨ
  obtain ⟨b, c, hbc⟩ := Ideal.mem_span_pair.mp hz
  have w195673 : f (MvPolynomial.X 0) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
    (hfm _).mpr (by simp [MvPolynomial.coeff_X])
  have w986196 : f (MvPolynomial.X 2) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
    (hfm _).mpr (by simp [MvPolynomial.coeff_X])
  have hx2 : f (MvPolynomial.X 2) ∈ Ideal.span {f (MvPolynomial.X 0)} := by
    have e : f (MvPolynomial.X 2) * (1 - f (MvPolynomial.X 2) * f c) =
        f a * f (MvPolynomial.X 0) := by
      have h' := hf2
      rw [hza, ← hbc] at h'
      simp only [map_add, map_mul, map_pow, hf1] at h'
      linear_combination h'
    have hu : IsUnit (1 - f (MvPolynomial.X 2) * f c) := by
      by_contra hn
      have h1 : 1 - f (MvPolynomial.X 2) * f c ∈ IsLocalRing.maximalIdeal _ :=
        (IsLocalRing.mem_maximalIdeal _).mpr hn
      have h2' : f (MvPolynomial.X 2) * f c ∈ IsLocalRing.maximalIdeal _ :=
        Ideal.mul_mem_right _ _ w986196
      exact (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime P)).ne_top
        ((Ideal.eq_top_iff_one _).mpr (by simpa using Ideal.add_mem _ h1 h2'))
    obtain ⟨u, hu'⟩ := hu
    refine Ideal.mem_span_singleton'.mpr ⟨f a * ↑u⁻¹, ?_⟩
    calc f a * ↑u⁻¹ * f (MvPolynomial.X 0)
        = f (MvPolynomial.X 2) * (1 - f (MvPolynomial.X 2) * f c) * ↑u⁻¹ := by rw [e]; ring
      _ = f (MvPolynomial.X 2) := by rw [← hu', mul_assoc, Units.mul_inv, mul_one]
  have hm : IsLocalRing.maximalIdeal (Localization.AtPrime P) ≤
      Ideal.span {f (MvPolynomial.X 0)} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro y hy
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hF : F ∈ Ideal.span (MvPolynomial.X '' Set.univ) := by
      rw [MvPolynomial.mem_ideal_span_X_image]
      intro m w118301
      have hF0 := (w224487 F).mp hy
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact (MvPolynomial.mem_support_iff.mp w118301) hF0
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra hh
        push Not at hh
        exact hm0 (Finsupp.ext hh)
      exact ⟨i, trivial, hi⟩
    have hle : Ideal.span (MvPolynomial.X '' Set.univ) ≤
        (Ideal.span {f (MvPolynomial.X 0)}).comap f := by
      rw [Ideal.span_le]
      rintro _ ⟨i, -, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      fin_cases i
      · exact Ideal.subset_span rfl
      · show f (MvPolynomial.X 1) ∈ _
        rw [hf1]
        exact zero_mem _
      · exact hx2
    exact Ideal.mem_comap.mpr (Ideal.mem_comap.mp (hle hF))
  by_cases hA : f A = 0
  · left
    obtain ⟨⟨s, hs⟩, hsA⟩ :=
      (IsLocalization.map_eq_zero_iff P.primeCompl _ (Ideal.Quotient.mk I A)).mp hA
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective s
    refine ⟨h, fun w918091 => hs ((w224487 h).mpr w918091), ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, mul_comm]
    exact hsA
  · right
    obtain ⟨d, b, hbu, hb⟩ := w739202 w195673 hm hA
    obtain ⟨⟨y, s⟩, w336925⟩ := IsLocalization.mk'_surjective P.primeCompl b
    dsimp only at w336925
    rw [← w336925] at hbu hb
    have hy := (IsLocalization.AtPrime.isUnit_mk'_iff _ P y s).mp hbu
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨h', hh'⟩ := Ideal.Quotient.mk_surjective (s : MvPolynomial (Fin 3) k ⧸ I)
    have e : algebraMap _ (Localization.AtPrime P) (Ideal.Quotient.mk I A * s) =
        algebraMap _ (Localization.AtPrime P)
          (Ideal.Quotient.mk I (MvPolynomial.X 0 ^ d * g)) := by
      have hb' : algebraMap _ (Localization.AtPrime P) (Ideal.Quotient.mk I A) =
          f (MvPolynomial.X 0) ^ d * IsLocalization.mk' _ (Ideal.Quotient.mk I g) s := hb
      rw [map_mul, hb', mul_assoc, IsLocalization.mk'_spec]
      simp only [f, RingHom.comp_apply, map_mul, map_pow]
    obtain ⟨⟨c', hc'⟩, hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl _).mp e
    obtain ⟨h'', rfl⟩ := Ideal.Quotient.mk_surjective c'
    have hs' : h'.coeff 0 ≠ 0 := fun w918091 => s.2 (by rw [← hh']; exact (w224487 h').mpr w918091)
    have hg' : g.coeff 0 ≠ 0 := fun w918091 => hy ((w224487 g).mpr w918091)
    have w120835 : h''.coeff 0 ≠ 0 := fun w918091 => hc' ((w224487 h'').mpr w918091)
    refine ⟨d, h' * h'', g * h'', ?_, ?_, ?_⟩
    · rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_eq,
        MvPolynomial.constantCoeff_eq]
      exact mul_ne_zero hs' w120835
    · rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_eq,
        MvPolynomial.constantCoeff_eq]
      exact mul_ne_zero hg' w120835
    · rw [← Ideal.Quotient.eq_zero_iff_mem]
      rw [← hh'] at hc
      simp only [map_sub, map_mul, map_pow] at hc ⊢
      linear_combination hc

theorem w006157 (k : Type) [Field k] (Ψ A : MvPolynomial (Fin 3) k) (h0 : Ψ.coeff 0 = 0)
    (h2 : Ψ.coeff (Finsupp.single 2 1) = 0) :
    (∃ h : MvPolynomial (Fin 3) k, h.coeff 0 ≠ 0 ∧
      A * h ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 0}) ∨
    ∃ (d : ℕ) (h g : MvPolynomial (Fin 3) k), h.coeff 0 ≠ 0 ∧ g.coeff 0 ≠ 0 ∧
      A * h - MvPolynomial.X 1 ^ d * g ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 0} := by
  set σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1 with hσ
  have w732630 : σ 0 = 1 := by rw [hσ]; exact Equiv.swap_apply_left 0 1
  have hσ1 : σ 1 = 0 := by rw [hσ]; exact Equiv.swap_apply_right 0 1
  have hσ2 : σ 2 = 2 := by rw [hσ]; exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have w466155 : ∀ i, σ (σ i) = i := by intro i; rw [hσ]; exact Equiv.swap_apply_self 0 1 i
  have hr : ∀ q : MvPolynomial (Fin 3) k,
      MvPolynomial.rename σ (MvPolynomial.rename σ q) = q := by
    intro q
    rw [MvPolynomial.rename_rename]
    have w759487 : (⇑σ ∘ ⇑σ) = id := funext w466155
    rw [w759487, MvPolynomial.rename_id_apply]
  have hc : ∀ q : MvPolynomial (Fin 3) k, (MvPolynomial.rename σ q).coeff 0 = q.coeff 0 := by
    intro q
    rw [← MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_rename,
      MvPolynomial.constantCoeff_eq]
  have w344415 : (MvPolynomial.rename σ Ψ).coeff (Finsupp.single 2 1) = 0 := by
    have key := MvPolynomial.coeff_rename_mapDomain σ σ.injective Ψ (Finsupp.single 2 1)
    rw [Finsupp.mapDomain_single, hσ2] at key
    rw [key, h2]
  have hI : ∀ x : MvPolynomial (Fin 3) k,
      x ∈ Ideal.span {MvPolynomial.X 2 - MvPolynomial.rename σ Ψ, MvPolynomial.X 1} →
      MvPolynomial.rename σ x ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 0} := by
    intro x hx
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hx
    rw [Ideal.mem_span_pair]
    refine ⟨MvPolynomial.rename σ a, MvPolynomial.rename σ b, ?_⟩
    rw [← hab, map_add, map_mul, map_mul, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X,
      hσ2, hσ1, hr]
  rcases w895119 k (MvPolynomial.rename σ Ψ) (MvPolynomial.rename σ A) (by rw [hc, h0]) w344415
    with ⟨h, hh, hA⟩ | ⟨d, h, g, hh, hg, hA⟩
  · left
    refine ⟨MvPolynomial.rename σ h, by rw [hc]; exact hh, ?_⟩
    have := hI _ hA
    rwa [map_mul, hr] at this
  · right
    refine ⟨d, MvPolynomial.rename σ h, MvPolynomial.rename σ g, by rw [hc]; exact hh,
      by rw [hc]; exact hg, ?_⟩
    have := hI _ hA
    rwa [map_sub, map_mul, map_mul, map_pow, MvPolynomial.rename_X, w732630, hr] at this

theorem w481742 (k : Type) [Field k] (Ψ A : MvPolynomial (Fin 3) k) (h0 : Ψ.coeff 0 = 0)
    (h2 : Ψ.coeff (Finsupp.single 2 1) = 0) :
    (∃ h : MvPolynomial (Fin 3) k, h.coeff 0 ≠ 0 ∧
      A * h ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 0 * MvPolynomial.X 1}) ∨
    (∃ (d : ℕ) (h g : MvPolynomial (Fin 3) k), h.coeff 0 ≠ 0 ∧ g.coeff 0 ≠ 0 ∧
      A * h - MvPolynomial.X 0 ^ d * g ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 1}) ∨
    ∃ (d : ℕ) (h g : MvPolynomial (Fin 3) k), h.coeff 0 ≠ 0 ∧ g.coeff 0 ≠ 0 ∧
      A * h - MvPolynomial.X 1 ^ d * g ∈ Ideal.span {MvPolynomial.X 2 - Ψ, MvPolynomial.X 0} := by
  rcases w895119 k Ψ A h0 h2 with ⟨h1, w420040, hA⟩ | w751357
  swap
  · exact Or.inr (Or.inl w751357)
  obtain ⟨w064955, w966260, hMN⟩ := Ideal.mem_span_pair.1 hA
  rcases w006157 k Ψ w966260 h0 h2 with ⟨h2', w004599, hN⟩ | ⟨e, h2', g, w004599, hg, hN⟩
  · obtain ⟨M2, N2, w026918⟩ := Ideal.mem_span_pair.1 hN
    refine Or.inl ⟨h1 * h2', ?_, ?_⟩
    · rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_eq,
        MvPolynomial.constantCoeff_eq]
      exact mul_ne_zero w420040 w004599
    · rw [Ideal.mem_span_pair]
      refine ⟨w064955 * h2' + MvPolynomial.X 1 * M2, N2, ?_⟩
      linear_combination h2' * hMN + MvPolynomial.X 1 * w026918
  · obtain ⟨M2, N2, w026918⟩ := Ideal.mem_span_pair.1 hN
    refine Or.inr (Or.inr ⟨e + 1, h1 * h2', g, ?_, hg, ?_⟩)
    · rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_eq,
        MvPolynomial.constantCoeff_eq]
      exact mul_ne_zero w420040 w004599
    · rw [Ideal.mem_span_pair]
      refine ⟨w064955 * h2' + MvPolynomial.X 1 * M2, MvPolynomial.X 1 * N2, ?_⟩
      linear_combination h2' * hMN + MvPolynomial.X 1 * w026918

def w412014 (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p)) :
    Subring (PadicAlgCl p) where
  carrier := {x | x ∈ L ∧ ‖x‖ ≤ 1}
  mul_mem' := fun ha hb => ⟨L.mul_mem ha.1 hb.1, by
    rw [norm_mul]
    exact (mul_le_mul ha.2 hb.2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)⟩
  one_mem' := ⟨L.one_mem, by simp⟩
  add_mem' := fun ha hb => ⟨L.add_mem ha.1 hb.1,
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨L.zero_mem, by simp⟩
  neg_mem' := fun ha => ⟨L.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

theorem w908957 (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p))
    (x : PadicAlgCl p) : x ∈ w412014 p L ↔ x ∈ L ∧ ‖x‖ ≤ 1 := Iff.rfl

def w121371 (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p)) :
    Ideal (w412014 p L) where
  carrier := {x | ‖(x : PadicAlgCl p)‖ < 1}
  add_mem' := fun {a b} ha hb => by
    show ‖((a : PadicAlgCl p) + (b : PadicAlgCl p))‖ < 1
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by
    show ‖((0 : w412014 p L) : PadicAlgCl p)‖ < 1
    simp
  smul_mem' := fun c x hx => by
    show ‖((c : PadicAlgCl p) * (x : PadicAlgCl p))‖ < 1
    rw [norm_mul]
    calc ‖(c : PadicAlgCl p)‖ * ‖(x : PadicAlgCl p)‖ ≤ 1 * ‖(x : PadicAlgCl p)‖ :=
          mul_le_mul_of_nonneg_right ((w908957 p L _).1 c.2).2 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hx

theorem w634013 (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p))
    (x : w412014 p L) :
    x ∈ w121371 p L ↔ ‖(x : PadicAlgCl p)‖ < 1 := Iff.rfl

theorem w618850 (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p)) :
    (w121371 p L).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x _ hx hxJ => ?_⟩
  · rw [w634013] at h
    simp at h
  · rw [w634013, not_lt] at hx
    have hx1 : ‖(x : PadicAlgCl p)‖ = 1 :=
      le_antisymm ((w908957 p L _).1 x.2).2 hx
    have hx0 : (x : PadicAlgCl p) ≠ 0 := by
      intro h; rw [h, norm_zero] at hx1; exact zero_ne_one hx1
    let y : w412014 p L := ⟨(x : PadicAlgCl p)⁻¹,
      (w908957 p L _).2 ⟨L.inv_mem ((w908957 p L _).1 x.2).1,
        by rw [norm_inv, hx1, inv_one]⟩⟩
    have hyx : (1 : w412014 p L) = y * x :=
      Subtype.ext (by simp [y, inv_mul_cancel₀ hx0])
    rw [hyx]
    exact J.mul_mem_left y hxJ

theorem w495677 (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p)) :
    ∃ (O : Subring (PadicAlgCl p)) (k : Type) (_ : Field k) (r : O →+* k),
      (∀ x : PadicAlgCl p, x ∈ O ↔ x ∈ L ∧ ‖x‖ ≤ 1) ∧ Function.Surjective r ∧
      ∀ x : O, r x = 0 ↔ ‖(x : PadicAlgCl p)‖ < 1 := by
  have := w618850 p L
  exact ⟨w412014 p L, _ ⧸ w121371 p L, Ideal.Quotient.field _,
    Ideal.Quotient.mk _, w908957 p L, Ideal.Quotient.mk_surjective,
    fun x => (Ideal.Quotient.eq_zero_iff_mem).trans (w634013 p L x)⟩

theorem w656828 (p : ℕ) [Fact p.Prime] (O : Subring (PadicAlgCl p))
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, A.coeff m ∈ O) :
    ∃ A' : MvPolynomial (Fin 3) O, MvPolynomial.map O.subtype A' = A := by
  have hr : A ∈ Set.range (MvPolynomial.map O.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨_, hA n⟩, rfl⟩
  exact hr

theorem w249704 (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p)) (Φ A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hΦ : ∀ m, Φ.coeff m ∈ L ∧ ‖Φ.coeff m‖ ≤ 1) (h0 : ‖Φ.coeff 0‖ < 1)
    (h2 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) (hA : ∀ m, A.coeff m ∈ L ∧ ‖A.coeff m‖ ≤ 1) :
    (∃ h M N W : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, h.coeff m ∈ L ∧ ‖h.coeff m‖ ≤ 1) ∧ ‖h.coeff 0‖ = 1 ∧
      (∀ m, N.coeff m ∈ L ∧ ‖N.coeff m‖ ≤ 1) ∧ (∀ m, W.coeff m ∈ L ∧ ‖W.coeff m‖ < 1) ∧
      A * h = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 1 * N + W) ∨
    ∃ (d : ℕ) (h g M N W : MvPolynomial (Fin 3) (PadicAlgCl p)), (∀ m, ‖h.coeff m‖ ≤ 1) ∧ ‖h.coeff 0‖ = 1 ∧
      (∀ m, ‖g.coeff m‖ ≤ 1) ∧ ‖g.coeff 0‖ = 1 ∧ (∀ m, ‖N.coeff m‖ ≤ 1) ∧ (∀ m, ‖W.coeff m‖ < 1) ∧
      A * h - MvPolynomial.X 0 ^ d * g = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 1 * N + W := by
  obtain ⟨O, k, _, r, hO, hr, hr0⟩ := w495677 p L
  obtain ⟨A', rfl⟩ := w656828 p O A fun m => (hO _).2 (hA m)
  obtain ⟨Φ', rfl⟩ := w656828 p O Φ fun m => (hO _).2 (hΦ m)
  have hc : ∀ (P : MvPolynomial (Fin 3) O) m,
      (MvPolynomial.map O.subtype P).coeff m = ((P.coeff m : O) : PadicAlgCl p) := by
    intro P m
    rw [MvPolynomial.coeff_map]
    rfl
  have hI : ∀ (P : MvPolynomial (Fin 3) O) m,
      (MvPolynomial.map O.subtype P).coeff m ∈ L ∧
        ‖(MvPolynomial.map O.subtype P).coeff m‖ ≤ 1 := by
    intro P m
    rw [hc]
    exact (hO _).1 (P.coeff m).2
  have w740289 : ∀ (P : MvPolynomial (Fin 3) O) m, (MvPolynomial.map r P).coeff m = 0 →
      ‖(MvPolynomial.map O.subtype P).coeff m‖ < 1 := by
    intro P m hP
    rw [hc]
    rw [MvPolynomial.coeff_map] at hP
    exact (hr0 _).1 hP
  have hunit : ∀ (P : MvPolynomial (Fin 3) O), (MvPolynomial.map r P).coeff 0 ≠ 0 →
      ‖(MvPolynomial.map O.subtype P).coeff 0‖ = 1 := by
    intro P hP
    refine le_antisymm (hI P 0).2 (not_lt.mp fun hlt => hP ?_)
    rw [hc] at hlt
    rw [MvPolynomial.coeff_map]
    exact (hr0 _).2 hlt
  have hz : ∀ m, ‖(MvPolynomial.map O.subtype Φ').coeff m‖ < 1 →
      (MvPolynomial.map r Φ').coeff m = 0 := by
    intro m hm
    rw [hc] at hm
    rw [MvPolynomial.coeff_map]
    exact (hr0 _).2 hm
  rcases w895119 k (MvPolynomial.map r Φ') (MvPolynomial.map r A') (hz 0 h0) (hz _ h2) with
    ⟨hb, w055743, hmem⟩ | ⟨d, hb, gb, w055743, w167613, hmem⟩
  · rw [Ideal.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    obtain ⟨h', rfl⟩ := MvPolynomial.map_surjective r hr hb
    obtain ⟨M', rfl⟩ := MvPolynomial.map_surjective r hr a
    obtain ⟨N', rfl⟩ := MvPolynomial.map_surjective r hr b
    set W' : MvPolynomial (Fin 3) O :=
      A' * h' - (MvPolynomial.X 2 - Φ') * M' - MvPolynomial.X 1 * N' with hW'
    have hW : MvPolynomial.map r W' = 0 := by
      simp only [hW', map_sub, map_mul, MvPolynomial.map_X]
      linear_combination -hab
    have heq : A' * h' = (MvPolynomial.X 2 - Φ') * M' + MvPolynomial.X 1 * N' + W' := by
      rw [hW']
      ring
    refine Or.inl ⟨MvPolynomial.map O.subtype h', MvPolynomial.map O.subtype M',
      MvPolynomial.map O.subtype N', MvPolynomial.map O.subtype W', hI h', hunit h' w055743, hI N',
      fun m => ⟨(hI W' m).1, w740289 W' m (by simp [hW])⟩, ?_⟩
    have := congrArg (MvPolynomial.map O.subtype) heq
    simp only [map_add, map_mul, map_sub, MvPolynomial.map_X] at this
    exact this
  · rw [Ideal.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    obtain ⟨h', rfl⟩ := MvPolynomial.map_surjective r hr hb
    obtain ⟨g', rfl⟩ := MvPolynomial.map_surjective r hr gb
    obtain ⟨M', rfl⟩ := MvPolynomial.map_surjective r hr a
    obtain ⟨N', rfl⟩ := MvPolynomial.map_surjective r hr b
    set W' : MvPolynomial (Fin 3) O := A' * h' - MvPolynomial.X 0 ^ d * g' -
      (MvPolynomial.X 2 - Φ') * M' - MvPolynomial.X 1 * N' with hW'
    have hW : MvPolynomial.map r W' = 0 := by
      simp only [hW', map_sub, map_mul, map_pow, MvPolynomial.map_X]
      linear_combination -hab
    have heq : A' * h' - MvPolynomial.X 0 ^ d * g' =
        (MvPolynomial.X 2 - Φ') * M' + MvPolynomial.X 1 * N' + W' := by
      rw [hW']
      ring
    refine Or.inr ⟨d, MvPolynomial.map O.subtype h', MvPolynomial.map O.subtype g',
      MvPolynomial.map O.subtype M', MvPolynomial.map O.subtype N', MvPolynomial.map O.subtype W',
      fun m => (hI h' m).2, hunit h' w055743, fun m => (hI g' m).2, hunit g' w167613,
      fun m => (hI N' m).2, fun m => w740289 W' m (by simp [hW]), ?_⟩
    have := congrArg (MvPolynomial.map O.subtype) heq
    simp only [map_add, map_mul, map_sub, map_pow, MvPolynomial.map_X] at this
    exact this

theorem w566792 {K : Type} [CommRing K] (O : Subring K) (P : MvPolynomial (Fin 3) K)
    (hP : ∀ m, P.coeff m ∈ O) : ∃ Q : MvPolynomial (Fin 3) O, MvPolynomial.map O.subtype Q = P := by
  have h : P ∈ Set.range (MvPolynomial.map O.subtype) := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun x hx => ?_
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hx
    exact ⟨⟨_, hP m⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := h
  exact ⟨Q, hQ⟩

theorem w476601 {R k : Type} [CommRing R] [Field k] (r : R →+* k)
    (hr : Function.Surjective r) (w819961 w418848 T S : MvPolynomial (Fin 3) R)
    (hb gb : MvPolynomial (Fin 3) k)
    (hmem : MvPolynomial.map r w819961 * hb - MvPolynomial.map r T * gb ∈
      Ideal.span {MvPolynomial.X 2 - MvPolynomial.map r w418848, MvPolynomial.map r S}) :
    ∃ ho go w463224 w839784 Wo : MvPolynomial (Fin 3) R, MvPolynomial.map r ho = hb ∧
      MvPolynomial.map r go = gb ∧ MvPolynomial.map r Wo = 0 ∧
      w819961 * ho - T * go = (MvPolynomial.X 2 - w418848) * w463224 + S * w839784 + Wo := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hmem
  obtain ⟨ho, w094721⟩ := MvPolynomial.map_surjective r hr hb
  obtain ⟨go, w815993⟩ := MvPolynomial.map_surjective r hr gb
  obtain ⟨w463224, w008207⟩ := MvPolynomial.map_surjective r hr a
  obtain ⟨w839784, w194282⟩ := MvPolynomial.map_surjective r hr b
  refine ⟨ho, go, w463224, w839784, w819961 * ho - T * go - (MvPolynomial.X 2 - w418848) * w463224 - S * w839784, w094721, w815993,
    ?_, by ring⟩
  simp only [map_sub, map_mul, MvPolynomial.map_X, w094721, w815993, w008207, w194282]
  linear_combination -hab

theorem w445859 {K : Type} [Field K] [Norm K] {L : Subfield K} {O : Subring K}
    (hO : ∀ x : K, x ∈ O ↔ x ∈ L ∧ ‖x‖ ≤ 1) (P : MvPolynomial (Fin 3) O) (m : Fin 3 →₀ ℕ) :
    (MvPolynomial.map O.subtype P).coeff m ∈ L ∧ ‖(MvPolynomial.map O.subtype P).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_map]
  exact (hO _).1 (P.coeff m).2

theorem w746263 {K k : Type} [Field K] [Norm K] [Field k] {L : Subfield K}
    {O : Subring K} (hO : ∀ x : K, x ∈ O ↔ x ∈ L ∧ ‖x‖ ≤ 1) {r : O →+* k}
    (w441061 : ∀ x : O, r x = 0 ↔ ‖(x : K)‖ < 1) (P : MvPolynomial (Fin 3) O)
    (hP : MvPolynomial.map r P = 0) (m : Fin 3 →₀ ℕ) :
    (MvPolynomial.map O.subtype P).coeff m ∈ L ∧ ‖(MvPolynomial.map O.subtype P).coeff m‖ < 1 := by
  have h := congrArg (fun Q => Q.coeff m) hP
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at h
  rw [MvPolynomial.coeff_map]
  exact ⟨((hO _).1 (P.coeff m).2).1, (w441061 _).1 h⟩

theorem w007094 {K k : Type} [Field K] [Norm K] [Field k] {L : Subfield K}
    {O : Subring K} (hO : ∀ x : K, x ∈ O ↔ x ∈ L ∧ ‖x‖ ≤ 1) {r : O →+* k}
    (w441061 : ∀ x : O, r x = 0 ↔ ‖(x : K)‖ < 1) (P : MvPolynomial (Fin 3) O)
    (hP : (MvPolynomial.map r P).coeff 0 ≠ 0) : ‖(MvPolynomial.map O.subtype P).coeff 0‖ = 1 := by
  refine le_antisymm (w445859 hO P 0).2 (not_lt.mp fun hlt => hP ?_)
  rw [MvPolynomial.coeff_map] at hlt ⊢
  exact (w441061 _).2 hlt

theorem w653686 (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p)) (Φ A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hΦ : ∀ m, Φ.coeff m ∈ L ∧ ‖Φ.coeff m‖ ≤ 1) (h0 : ‖Φ.coeff 0‖ < 1)
    (h2 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) (hA : ∀ m, A.coeff m ∈ L ∧ ‖A.coeff m‖ ≤ 1) :
    (∃ h M N W : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, h.coeff m ∈ L ∧ ‖h.coeff m‖ ≤ 1) ∧ ‖h.coeff 0‖ = 1 ∧
      (∀ m, N.coeff m ∈ L ∧ ‖N.coeff m‖ ≤ 1) ∧ (∀ m, W.coeff m ∈ L ∧ ‖W.coeff m‖ < 1) ∧
      A * h = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 0 * MvPolynomial.X 1 * N + W) ∨
    (∃ (d : ℕ) (h g M N W : MvPolynomial (Fin 3) (PadicAlgCl p)), (∀ m, ‖h.coeff m‖ ≤ 1) ∧ ‖h.coeff 0‖ = 1 ∧
      (∀ m, ‖g.coeff m‖ ≤ 1) ∧ ‖g.coeff 0‖ = 1 ∧ (∀ m, ‖N.coeff m‖ ≤ 1) ∧ (∀ m, ‖W.coeff m‖ < 1) ∧
      A * h - MvPolynomial.X 0 ^ d * g = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 1 * N + W) ∨
    ∃ (d : ℕ) (h g M N W : MvPolynomial (Fin 3) (PadicAlgCl p)), (∀ m, ‖h.coeff m‖ ≤ 1) ∧ ‖h.coeff 0‖ = 1 ∧
      (∀ m, ‖g.coeff m‖ ≤ 1) ∧ ‖g.coeff 0‖ = 1 ∧ (∀ m, ‖N.coeff m‖ ≤ 1) ∧ (∀ m, ‖W.coeff m‖ < 1) ∧
      A * h - MvPolynomial.X 1 ^ d * g = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 0 * N + W := by
  obtain ⟨O, k, _, r, hO, hsurj, w441061⟩ := w495677 p L
  obtain ⟨w819961, w755786⟩ := w566792 O A fun m => (hO _).2 (hA m)
  obtain ⟨w418848, w851040⟩ := w566792 O Φ fun m => (hO _).2 (hΦ m)
  have w418967 : ∀ m, ‖Φ.coeff m‖ < 1 → (MvPolynomial.map r w418848).coeff m = 0 := by
    intro m hm
    rw [MvPolynomial.coeff_map]
    refine (w441061 _).2 ?_
    have h := congrArg (fun Q => Q.coeff m) w851040
    simp only [MvPolynomial.coeff_map] at h
    rw [← h] at hm
    exact hm
  rcases w481742 k (MvPolynomial.map r w418848) (MvPolynomial.map r w819961) (w418967 0 h0)
      (w418967 _ h2) with ⟨hb, w055743, hmem⟩ | ⟨d, hb, gb, w055743, w167613, hmem⟩ | ⟨d, hb, gb, w055743, w167613, hmem⟩
  · obtain ⟨ho, go, w463224, w839784, Wo, w094721, -, w909655, hrel⟩ :=
      w476601 r hsurj w819961 w418848 0 (MvPolynomial.X 0 * MvPolynomial.X 1) hb 0
        (by simpa using hmem)
    have e := congrArg (MvPolynomial.map O.subtype) hrel
    simp only [map_sub, map_mul, map_add, MvPolynomial.map_X, w755786, w851040, zero_mul,
      sub_zero] at e
    refine Or.inl ⟨_, _, _, _, w445859 hO ho, w007094 hO w441061 ho
      (by rw [w094721]; exact w055743), w445859 hO w839784, w746263 hO w441061 Wo w909655, e⟩
  · obtain ⟨ho, go, w463224, w839784, Wo, w094721, w815993, w909655, hrel⟩ :=
      w476601 r hsurj w819961 w418848 (MvPolynomial.X 0 ^ d) (MvPolynomial.X 1) hb gb
        (by simpa using hmem)
    have e := congrArg (MvPolynomial.map O.subtype) hrel
    simp only [map_sub, map_mul, map_add, map_pow, MvPolynomial.map_X, w755786, w851040] at e
    exact Or.inr (Or.inl ⟨d, _, _, _, _, _, fun m => (w445859 hO ho m).2,
      w007094 hO w441061 ho (by rw [w094721]; exact w055743),
      fun m => (w445859 hO go m).2,
      w007094 hO w441061 go (by rw [w815993]; exact w167613),
      fun m => (w445859 hO w839784 m).2, fun m => (w746263 hO w441061 Wo w909655 m).2, e⟩)
  · obtain ⟨ho, go, w463224, w839784, Wo, w094721, w815993, w909655, hrel⟩ :=
      w476601 r hsurj w819961 w418848 (MvPolynomial.X 1 ^ d) (MvPolynomial.X 0) hb gb
        (by simpa using hmem)
    have e := congrArg (MvPolynomial.map O.subtype) hrel
    simp only [map_sub, map_mul, map_add, map_pow, MvPolynomial.map_X, w755786, w851040] at e
    exact Or.inr (Or.inr ⟨d, _, _, _, _, _, fun m => (w445859 hO ho m).2,
      w007094 hO w441061 ho (by rw [w094721]; exact w055743),
      fun m => (w445859 hO go m).2,
      w007094 hO w441061 go (by rw [w815993]; exact w167613),
      fun m => (w445859 hO w839784 m).2, fun m => (w746263 hO w441061 Wo w909655 m).2, e⟩)

theorem w797464 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η)
    {A h g M N W : MvPolynomial (Fin 3) (PadicAlgCl p)} {d : ℕ}
    (hh : ∀ m, ‖h.coeff m‖ ≤ 1) (w767044 : ‖h.coeff 0‖ = 1) (hg : ∀ m, ‖g.coeff m‖ ≤ 1)
    (hg0 : ‖g.coeff 0‖ = 1) (hN : ∀ m, ‖N.coeff m‖ ≤ 1) (hW : ∀ m, ‖W.coeff m‖ < 1)
    (hrel : A * h - MvPolynomial.X 0 ^ d * g = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 1 * N + W) {γ μ : PadicAlgCl p}
    (w573381 : ∀ ρ, w668408 c 0 ρ → H.v 0 ρ (algebraMap (PadicAlgCl p) F γ * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F μ)) :
    ‖γ‖ ≤ ‖μ‖ := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hγ : γ ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hlt
    exact (not_lt.mpr (norm_nonneg μ)) hlt
  have w077928 : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  obtain ⟨e, he1, w706962⟩ : ∃ e : PadicAlgCl p, ‖e‖ < 1 ∧ ∀ m, ‖W.coeff m‖ ≤ ‖e‖ := by
    rcases W.support.eq_empty_or_nonempty with hs | hs
    · refine ⟨0, by simp, fun m => ?_⟩
      by_cases hm : W.coeff m = 0
      · simp [hm]
      · have hm' := MvPolynomial.mem_support_iff.mpr hm
        simp [hs] at hm'
    · obtain ⟨m0, -, hm0⟩ := W.support.exists_max_image (fun m => ‖W.coeff m‖) hs
      refine ⟨W.coeff m0, hW m0, fun m => ?_⟩
      by_cases hm : W.coeff m = 0
      · rw [hm, norm_zero]; exact norm_nonneg _
      · exact hm0 m (MvPolynomial.mem_support_iff.mpr hm)
  have w646646 : 0 ≤ max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) := le_max_of_le_left (norm_nonneg c)
  have hM1 : max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) < 1 :=
    max_lt hE.thin (max_lt he1 ((div_lt_one w077928).mpr hlt))
  obtain ⟨ρ, w538380, w653026⟩ := w165698 p (Real.rpow_nonneg w646646 (((d + 1 : ℕ) : ℝ)⁻¹))
    (Real.rpow_lt_one w646646 hM1 (by positivity))
  have w401770 : 0 ≤ ‖ρ‖ := norm_nonneg ρ
  have w707894 : max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) < ‖ρ‖ ^ (d + 1) := by
    have hp := pow_lt_pow_left₀ w538380 (Real.rpow_nonneg w646646 _) (Nat.succ_ne_zero d)
    rwa [Real.rpow_inv_natCast_pow w646646 (Nat.succ_ne_zero d)] at hp
  have w457600 : ‖ρ‖ ^ (d + 1) ≤ ‖ρ‖ ^ d := pow_le_pow_of_le_one w401770 w653026.le (Nat.le_succ d)
  have w123418 : ‖ρ‖ ^ (d + 1) ≤ ‖ρ‖ := pow_le_of_le_one w401770 w653026.le (Nat.succ_ne_zero d)
  have hcM : ‖c‖ ≤ max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) := le_max_left _ _
  have w526117 : ‖e‖ ≤ max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) := le_max_of_le_right (le_max_left _ _)
  have w724914 : ‖μ‖ / ‖γ‖ ≤ max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) :=
    le_max_of_le_right (le_max_right _ _)
  have w083854 : 0 < ‖ρ‖ := by linarith
  have w452393 : ρ ≠ 0 := norm_pos_iff.mp w083854
  have hA : w668408 c 0 ρ := by
    unfold w668408
    exact ⟨Or.inr rfl, w452393, w653026, by rw [norm_zero, max_eq_right w401770]; linarith⟩
  obtain ⟨hcmp, -, w525928⟩ := w711990 p H
  obtain ⟨w700477, w916552⟩ := w382176 p hE H hF hA
  have hlt' : ∀ s t : PadicAlgCl p, ‖s‖ < ‖t‖ →
      H.v 0 ρ (algebraMap (PadicAlgCl p) F s) < H.v 0 ρ (algebraMap (PadicAlgCl p) F t) :=
    fun s t hst => not_le.mp fun hle => absurd ((hcmp 0 ρ t s).mp hle) (not_le.mpr hst)
  obtain ⟨ev, w000881⟩ : ∃ ev : MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p] F,
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] = ev := ⟨_, rfl⟩
  simp only [w000881] at w700477 w916552 w573381
  have w432456 : ev Φ = η := by rw [← w000881]; exact hE.root.symm
  have w966046 : ev (MvPolynomial.X 0) = z := by rw [← w000881]; simp
  have hX1 : ev (MvPolynomial.X 1) = algebraMap (PadicAlgCl p) F c / z := by rw [← w000881]; simp
  have hX2 : ev (MvPolynomial.X 2) = η := by rw [← w000881]; simp
  have key : ev A * ev h = z ^ d * ev g +
      (algebraMap (PadicAlgCl p) F c / z * ev N + ev W) := by
    have hr := congrArg ev hrel
    simp only [map_sub, map_mul, map_add, map_pow, w966046, hX1, hX2, w432456, sub_self, zero_mul,
      zero_add] at hr
    linear_combination hr
  have w735866 : H.v 0 ρ (ev h) = 1 := w916552 h hh w767044
  have w173606 : H.v 0 ρ (ev g) = 1 := w916552 g hg hg0
  have w974297 : H.v 0 ρ (ev N) ≤ 1 := by
    have hb := w700477 N 1 (fun m => by simpa using hN m)
    simpa using hb
  have w002246 : H.v 0 ρ (ev W) ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F e) := w700477 W e w706962
  have w483633 := w525928 ρ hA
  have hT : H.v 0 ρ (z ^ d * ev g) = H.v 0 ρ (algebraMap (PadicAlgCl p) F (ρ ^ d)) := by
    rw [Valuation.map_mul, w173606, mul_one, Valuation.map_pow, w483633, map_pow, Valuation.map_pow]
  have hR1 : H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z * ev N) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (ρ ^ d)) := by
    calc H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z * ev N)
        = H.v 0 ρ (algebraMap (PadicAlgCl p) F (c / ρ)) * H.v 0 ρ (ev N) := by
          rw [Valuation.map_mul, Valuation.map_div, w483633, map_div₀, Valuation.map_div]
      _ ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F (c / ρ)) * 1 := by gcongr
      _ = H.v 0 ρ (algebraMap (PadicAlgCl p) F (c / ρ)) := mul_one _
      _ < H.v 0 ρ (algebraMap (PadicAlgCl p) F (ρ ^ d)) := hlt' _ _ (by
          rw [norm_div, norm_pow, div_lt_iff₀ w083854, ← pow_succ]; linarith)
  have w043364 : H.v 0 ρ (ev W) < H.v 0 ρ (algebraMap (PadicAlgCl p) F (ρ ^ d)) :=
    lt_of_le_of_lt w002246 (hlt' _ _ (by rw [norm_pow]; linarith))
  have hy : H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z * ev N + ev W) <
      H.v 0 ρ (z ^ d * ev g) := by
    rw [hT]; exact Valuation.map_add_lt _ hR1 w043364
  have hAv : H.v 0 ρ (ev A) = H.v 0 ρ (algebraMap (PadicAlgCl p) F (ρ ^ d)) := by
    have hk := congrArg (H.v 0 ρ) key
    rw [Valuation.map_mul, w735866, mul_one, Valuation.map_add_eq_of_lt_left _ hy, hT] at hk
    exact hk
  have hfin := w573381 ρ hA
  rw [Valuation.map_mul, hAv, ← Valuation.map_mul, ← map_mul] at hfin
  have hn := (hcmp 0 ρ _ _).mp hfin
  rw [norm_mul, norm_pow] at hn
  have hq : ‖μ‖ / ‖γ‖ < ‖ρ‖ ^ d := by linarith
  rw [div_lt_iff₀ w077928] at hq
  linarith

theorem w894952 (p : ℕ) [Fact p.Prime] (W : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hW : ∀ m, ‖W.coeff m‖ < 1) : ∃ w : PadicAlgCl p, ‖w‖ < 1 ∧ ∀ m, ‖W.coeff m‖ ≤ ‖w‖ := by
  rcases W.support.eq_empty_or_nonempty with h | h
  · refine ⟨0, by simp, fun m => ?_⟩
    have : W.coeff m = 0 := by
      rw [← MvPolynomial.notMem_support_iff, h]
      simp
    simp [this]
  · obtain ⟨m0, -, hm0⟩ := W.support.exists_max_image (fun m => ‖W.coeff m‖) h
    refine ⟨W.coeff m0, hW m0, fun m => ?_⟩
    by_cases hm : m ∈ W.support
    · exact hm0 m hm
    · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]
      exact norm_nonneg _

theorem w695682 (p : ℕ) [Fact p.Prime] {x u : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hu : u < 1) (d : ℕ) :
    ∃ ρ : PadicAlgCl p, x < ‖ρ‖ ∧ ‖ρ‖ < 1 ∧ ‖ρ‖ < (x / ‖ρ‖) ^ d ∧ u < (x / ‖ρ‖) ^ d := by
  set u' := max u ((1 + x) / 2) with w930210
  have hu' : u' < 1 := max_lt hu (by linarith)
  have hd : (0 : ℝ) < d + 1 := by positivity
  have w328243 : 0 < x * (1 - u') / (d + 1) := div_pos (mul_pos hx (by linarith)) hd
  obtain ⟨ρ, h1, h2⟩ := w165698 p hx.le
    (lt_min (by linarith : x < (1 + x) / 2) (by linarith : x < x + x * (1 - u') / (d + 1)))
  set r := ‖ρ‖ with w350856
  have hr : 0 < r := lt_trans hx h1
  have hb1 : r < (1 + x) / 2 := lt_of_lt_of_le h2 (min_le_left _ _)
  have hb2 : r < x + x * (1 - u') / (d + 1) := lt_of_lt_of_le h2 (min_le_right _ _)
  have hb2' : (r - x) * (d + 1) < x * (1 - u') := by
    have : r - x < x * (1 - u') / (d + 1) := by linarith
    exact (lt_div_iff₀ hd).mp this
  have hxr : x / r ≤ 1 := (div_le_one hr).mpr h1.le
  have w448676 : 0 ≤ x / r := div_nonneg hx.le hr.le
  have w928390 := one_add_mul_le_pow (a := x / r - 1) (by linarith) d
  rw [add_sub_cancel] at w928390
  have w036682 : u' < 1 + (d : ℝ) * (x / r - 1) := by
    have e1 : (d : ℝ) * (x / r - 1) = -((d : ℝ) * (r - x) / r) := by
      field_simp
      ring
    rw [e1]
    have e2 : (d : ℝ) * (r - x) / r < 1 - u' := by
      rw [div_lt_iff₀ hr]
      have w579870 : (0 : ℝ) ≤ d := by positivity
      have hrx : 0 ≤ r - x := by linarith
      nlinarith
    linarith
  have w399561 : (1 + x) / 2 ≤ u' := le_max_right _ _
  have w400025 : u ≤ u' := le_max_left _ _
  refine ⟨ρ, h1, by linarith, ?_, ?_⟩ <;> linarith

theorem w181530 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η) (hc : c ≠ 0)
    {A h g M N W : MvPolynomial (Fin 3) (PadicAlgCl p)} {d : ℕ}
    (hh : ∀ m, ‖h.coeff m‖ ≤ 1) (w767044 : ‖h.coeff 0‖ = 1) (hg : ∀ m, ‖g.coeff m‖ ≤ 1)
    (hg0 : ‖g.coeff 0‖ = 1) (hN : ∀ m, ‖N.coeff m‖ ≤ 1) (hW : ∀ m, ‖W.coeff m‖ < 1)
    (hrel : A * h - MvPolynomial.X 1 ^ d * g = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 0 * N + W) {γ μ : PadicAlgCl p}
    (w573381 : ∀ ρ, w668408 c 0 ρ → H.v 0 ρ (algebraMap (PadicAlgCl p) F γ * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F μ)) :
    ‖γ‖ ≤ ‖μ‖ := by
  by_contra hlt
  rw [not_le] at hlt
  have hγ : 0 < ‖γ‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  obtain ⟨w, hw1, w293587⟩ := w894952 p W hW
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨ρ, w653026, w337119, w600184, w012733⟩ := w695682 p (u := max ‖w‖ (‖μ‖ / ‖γ‖)) hcpos
    hE.thin (max_lt hw1 ((div_lt_one hγ).mpr hlt)) d
  have w223311 : w668408 c 0 ρ := by
    refine ⟨Or.inr rfl, ?_, w337119, ?_⟩
    · rintro rfl
      rw [norm_zero] at w653026
      linarith
    · rw [norm_zero, max_eq_right (norm_nonneg _)]
      exact w653026
  obtain ⟨w303792, -, w061565⟩ := w711990 p H
  obtain ⟨w248989, w600045⟩ := w382176 p hE H hF w223311
  set ι := algebraMap (PadicAlgCl p) F with hι
  set e := MvPolynomial.aeval (R := PadicAlgCl p) ![z, ι c / z, η] with he
  set V := H.v 0 ρ with hV
  have hz : V z = V (ι ρ) := w061565 ρ w223311
  have w000881 : e A * e h = (ι c / z) ^ d * e g + (z * e N + e W) := by
    have h1 := congrArg e hrel
    have w966046 : e (MvPolynomial.X 0) = z := by simp [he]
    have hX1 : e (MvPolynomial.X 1) = ι c / z := by simp [he]
    have hX2 : e (MvPolynomial.X 2) = η := by simp [he]
    have hΦ : e Φ = η := hE.root.symm
    simp only [map_sub, map_mul, map_add, map_pow, w966046, hX1, hX2, hΦ, sub_self, zero_mul,
      zero_add] at h1
    rw [sub_eq_iff_eq_add] at h1
    rw [h1]
    ring
  have w735866 : V (e h) = 1 := w600045 h hh w767044
  have w173606 : V (e g) = 1 := w600045 g hg hg0
  have w974297 : V (e N) ≤ 1 := by
    have := w248989 N 1 (by simpa using hN)
    simpa using this
  have w002246 : V (e W) ≤ V (ι w) := w248989 W w w293587
  set q : PadicAlgCl p := (c / ρ) ^ d with hq
  have hnq : ‖q‖ = (‖c‖ / ‖ρ‖) ^ d := by rw [hq, norm_pow, norm_div]
  have w008990 : V ((ι c / z) ^ d) = V (ι q) := by
    rw [map_pow, map_div₀, hz, hq]
    simp only [map_pow, map_div₀]
  have hlt' : ∀ s : PadicAlgCl p, ‖s‖ < ‖q‖ → V (ι s) < V (ι q) := fun s hs =>
    lt_of_not_ge fun h' => (not_le.mpr hs) ((w303792 0 ρ q s).mp h')
  have w740289 : V (z * e N + e W) < V (ι q) := by
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]
      calc V z * V (e N) ≤ V z * 1 := by gcongr
        _ = V (ι ρ) := by rw [mul_one, hz]
        _ < V (ι q) := hlt' ρ (by rw [hnq]; exact w600184)
    · exact lt_of_le_of_lt w002246 (hlt' w (by rw [hnq]; exact lt_of_le_of_lt (le_max_left _ _) w012733))
  have w619423 : V ((ι c / z) ^ d * e g) = V (ι q) := by rw [map_mul, w173606, mul_one, w008990]
  have hA : V (e A) = V (ι q) := by
    have := congrArg V w000881
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [w619423]; exact w740289), w619423, map_mul, w735866,
      mul_one] at this
    exact this
  have h2 := w573381 ρ w223311
  rw [map_mul, hA, ← map_mul, ← map_mul] at h2
  have h3 := (w303792 0 ρ (γ * q) μ).mp h2
  rw [norm_mul, hnq] at h3
  have h4 : ‖μ‖ / ‖γ‖ < (‖c‖ / ‖ρ‖) ^ d := lt_of_le_of_lt (le_max_right _ _) w012733
  rw [div_lt_iff₀ hγ] at h4
  linarith

theorem w109015 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) : (0 : F) ∈ v807956 z c η := by
  refine ⟨0, 1, ?_, ?_, ?_, ?_⟩
  · intro m; simp
  · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  · simp
  · simp

theorem w537273 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η)
    (L : Subfield (PadicAlgCl p)) (ϖ : PadicAlgCl p) (hϖ : ‖ϖ‖ < 1)
    (hdisc : ∀ x ∈ L, ‖x‖ < 1 → ‖x‖ ≤ ‖ϖ‖) (w916902 : c ∈ L) (w592778 : ∀ m, Φ.coeff m ∈ L)
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p)) (w748681 : ∀ m, A.coeff m ∈ L) (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) {μ : PadicAlgCl p} (hμ : μ ≠ 0)
    (w573381 : ∀ a ρ, w668408 c a ρ → H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B) ≤
      H.v a ρ (algebraMap (PadicAlgCl p) F μ)) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B / algebraMap (PadicAlgCl p) F μ ∈ v807956 z c η := by
  have hz : z ≠ 0 := fun h => X_ne_zero (transcendental_iff.mp hE.free X (by simp [h]))
  set ev := MvPolynomial.aeval (R := PadicAlgCl p) ![z, algebraMap (PadicAlgCl p) F c / z, η]
    with w000881
  have e0 : ev (MvPolynomial.X 0) = z := by simp [w000881]
  have e1 : ev (MvPolynomial.X 1) = algebraMap (PadicAlgCl p) F c / z := by simp [w000881]
  have e2 : ev (MvPolynomial.X 2) = η := by simp [w000881]
  have w322887 : ev Φ = η := hE.root.symm
  obtain ⟨w873201, w401770⟩ := w427570.w540710 p c hE.thin
  obtain ⟨w303792, w466936, -⟩ := w711990 p H
  have w847921 : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖P.coeff m‖ ≤ 1) →
      ‖P.coeff 0‖ = 1 → ∀ a ρ, w668408 c a ρ → H.v a ρ (ev P) = 1 :=
    fun P h1 h0 a ρ hA => (w382176 p hE H hF hA).2 P h1 h0
  have hinv : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖P.coeff m‖ ≤ 1) →
      ‖P.coeff 0‖ = 1 → (ev P)⁻¹ ∈ v807956 z c η := by
    intro P h1 h0
    refine ⟨1, P, ?_, h1, h0, ?_⟩
    · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
    · rw [map_one, one_div]
  have w713276 : ∀ g : F, H.v 0 w873201 g = 1 → g ≠ 0 := by
    intro g hg h0
    rw [h0, map_zero] at hg
    exact zero_ne_one hg
  set t := ev A / ev B with w709570
  by_cases w846707 : t = 0
  · rw [w846707, zero_div]; exact w109015 p z η c
  obtain ⟨x0, hx0, w380543⟩ := w466936 0 w873201 t w846707
  have key : ∀ n : ℕ, ∀ (γ : PadicAlgCl p) (A' : MvPolynomial (Fin 3) (PadicAlgCl p)) (w : F),
      γ ∈ L → (∀ m, A'.coeff m ∈ L ∧ ‖A'.coeff m‖ ≤ 1) → w⁻¹ ∈ v807956 z c η →
      (∀ a ρ, w668408 c a ρ → H.v a ρ w = 1) → t = algebraMap (PadicAlgCl p) F γ * ev A' / w →
      ‖γ * ϖ ^ n‖ < ‖x0‖ → t / algebraMap (PadicAlgCl p) F μ ∈ v807956 z c η := by
    intro n
    induction n with
    | zero =>
      intro γ A' w hγ hA' hw hvw w895881 hn
      exfalso
      have hA1 := (w382176 p hE H hF w401770).1 A' 1 (fun m => by simpa using (hA' m).2)
      simp only [map_one] at hA1
      have hγx : H.v 0 w873201 (algebraMap (PadicAlgCl p) F γ) ≤
          H.v 0 w873201 (algebraMap (PadicAlgCl p) F x0) :=
        (w303792 0 w873201 γ x0).2 (by simpa using hn.le)
      have h1 : H.v 0 w873201 t ≤ H.v 0 w873201 (algebraMap (PadicAlgCl p) F x0) := by
        rw [w895881, map_div₀, hvw 0 w873201 w401770, div_one, map_mul]
        calc H.v 0 w873201 (algebraMap (PadicAlgCl p) F γ) * H.v 0 w873201 (ev A')
            ≤ H.v 0 w873201 (algebraMap (PadicAlgCl p) F γ) * 1 := by gcongr
          _ ≤ _ := by rw [mul_one]; exact hγx
      exact absurd w380543 (not_lt.mpr h1)
    | succ n ih =>
      intro γ A' w hγ hA' hw hvw w895881 hn
      have hw0 : w ≠ 0 := w713276 w (hvw 0 w873201 w401770)
      have w763155 : ∀ m, Φ.coeff m ∈ L ∧ ‖Φ.coeff m‖ ≤ 1 := fun m => ⟨w592778 m, hE.int m⟩
      have w160419 : algebraMap (PadicAlgCl p) F γ * ev A' = t * w := by
        rw [w895881]; field_simp
      have hv' : ∀ ρ, w668408 c 0 ρ → H.v 0 ρ (algebraMap (PadicAlgCl p) F γ *
          MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A') ≤
          H.v 0 ρ (algebraMap (PadicAlgCl p) F μ) := by
        intro ρ hA
        change H.v 0 ρ (algebraMap (PadicAlgCl p) F γ * ev A') ≤ _
        rw [w160419, map_mul, hvw 0 ρ hA, mul_one]
        exact w573381 0 ρ hA
      have fin : ‖γ‖ ≤ ‖μ‖ → t / algebraMap (PadicAlgCl p) F μ ∈ v807956 z c η := by
        intro w500086
        have hmem : ev (MvPolynomial.C (γ / μ) * A') ∈ v807956 z c η := by
          refine ⟨MvPolynomial.C (γ / μ) * A', 1, ?_, ?_, ?_, ?_⟩
          · intro m
            rw [MvPolynomial.coeff_C_mul, norm_mul, norm_div]
            have h1 : ‖γ‖ / ‖μ‖ ≤ 1 := div_le_one_of_le₀ w500086 (norm_nonneg _)
            calc ‖γ‖ / ‖μ‖ * ‖A'.coeff m‖ ≤ 1 * 1 :=
                mul_le_mul h1 (hA' m).2 (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
          · simp
          · rw [map_one, div_one]
        convert w427570.w072307 p hmem hw using 1
        have w404725 : algebraMap (PadicAlgCl p) F μ ≠ 0 := by simpa using hμ
        rw [w895881, map_mul, MvPolynomial.aeval_C, map_div₀]
        field_simp
      have zc : ∀ h N' : MvPolynomial (Fin 3) (PadicAlgCl p),
          (∀ m, h.coeff m ∈ L ∧ ‖h.coeff m‖ ≤ 1) → ‖h.coeff 0‖ = 1 →
          (∀ m, N'.coeff m ∈ L ∧ ‖N'.coeff m‖ < 1) → ev A' * ev h = ev N' →
          t / algebraMap (PadicAlgCl p) F μ ∈ v807956 z c η := by
        intro h N' hh w767044 hN' hrel
        have w735866 := w847921 h (fun m => (hh m).2) w767044
        have w842898 : ev h ≠ 0 := w713276 _ (w735866 0 w873201 w401770)
        have w595136 : N' ≠ 0 := by
          rintro rfl
          rw [map_zero, mul_eq_zero] at hrel
          rcases hrel with h1 | h1
          · exact w846707 (by rw [w895881, h1, mul_zero, zero_div])
          · exact w842898 h1
        have hsupp : N'.support.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
        obtain ⟨m0, hm0, hmax⟩ := N'.support.exists_max_image (fun m => ‖N'.coeff m‖) hsupp
        set e := N'.coeff m0 with w768611
        have he0 : e ≠ 0 := MvPolynomial.mem_support_iff.mp hm0
        have hle : ∀ m, ‖N'.coeff m‖ ≤ ‖e‖ := by
          intro m
          by_cases hm : m ∈ N'.support
          · exact hmax m hm
          · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]; exact norm_nonneg _
        have w370718 : ‖e‖ ≤ ‖ϖ‖ := hdisc e (hN' m0).1 (hN' m0).2
        have w872062 : ∀ m, (MvPolynomial.C e⁻¹ * N').coeff m ∈ L ∧
            ‖(MvPolynomial.C e⁻¹ * N').coeff m‖ ≤ 1 := by
          intro m
          rw [MvPolynomial.coeff_C_mul]
          refine ⟨L.mul_mem (L.inv_mem (hN' m0).1) (hN' m).1, ?_⟩
          rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr he0), mul_one]
          exact hle m
        have hNe : ev N' = algebraMap (PadicAlgCl p) F e * ev (MvPolynomial.C e⁻¹ * N') := by
          rw [map_mul, MvPolynomial.aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ he0,
            map_one, one_mul]
        refine ih (γ * e) (MvPolynomial.C e⁻¹ * N') (w * ev h) (L.mul_mem hγ (hN' m0).1) w872062
          ?_ ?_ ?_ ?_
        · rw [mul_inv]; exact w427570.w072307 p hw (hinv h (fun m => (hh m).2) w767044)
        · intro a ρ hA; rw [map_mul, hvw a ρ hA, w735866 a ρ hA, mul_one]
        · rw [w895881, map_mul, div_eq_div_iff hw0 (mul_ne_zero hw0 w842898)]
          calc algebraMap (PadicAlgCl p) F γ * ev A' * (w * ev h)
              = algebraMap (PadicAlgCl p) F γ * (ev A' * ev h) * w := by ring
            _ = _ := by rw [hrel, hNe]; ring
        · calc ‖γ * e * ϖ ^ n‖ = ‖γ‖ * ‖e‖ * ‖ϖ‖ ^ n := by rw [norm_mul, norm_mul, norm_pow]
            _ ≤ ‖γ‖ * ‖ϖ‖ * ‖ϖ‖ ^ n := by gcongr
            _ = ‖γ * ϖ ^ (n + 1)‖ := by rw [norm_mul, norm_pow, pow_succ]; ring
            _ < ‖x0‖ := hn
      by_cases hc : c = 0
      · rcases w249704 p L Φ A' w763155 hE.zero hE.one hA' with
          ⟨h, M, N, W, hh, w767044, hN, hW, hrel⟩ | ⟨d, h, g, M, N, W, hh, w767044, hg, hg0, hN, hW, hrel⟩
        · refine zc h W hh w767044 hW ?_
          have h1 := congrArg ev hrel
          rw [hc, map_zero, zero_div] at e1
          simp only [map_add, map_mul, map_sub, e1, e2, w322887, sub_self, zero_mul, zero_add] at h1
          exact h1
        · exact fin (w797464 p hE H hF hh w767044 hg hg0 hN hW hrel hv')
      · rcases w653686 p L Φ A' w763155 hE.zero hE.one hA' with
          ⟨h, M, N, W, hh, w767044, hN, hW, hrel⟩ |
          ⟨d, h, g, M, N, W, hh, w767044, hg, hg0, hN, hW, hrel⟩ |
          ⟨d, h, g, M, N, W, hh, w767044, hg, hg0, hN, hW, hrel⟩
        · refine zc h (MvPolynomial.C c * N + W) hh w767044 ?_ ?_
          · intro m
            rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]
            refine ⟨L.add_mem (L.mul_mem w916902 (hN m).1) (hW m).1, ?_⟩
            have w133564 : ‖c * N.coeff m‖ < 1 := by
              rw [norm_mul]
              exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hN m).2) hE.thin
            exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt w133564 (hW m).2)
          · have h1 := congrArg ev hrel
            simp only [map_add, map_mul, map_sub, e0, e1, e2, w322887, sub_self, zero_mul,
              zero_add] at h1
            rw [h1, map_add, map_mul, MvPolynomial.aeval_C]
            congr 1
            field_simp
        · exact fin (w797464 p hE H hF hh w767044 hg hg0 hN hW hrel hv')
        · exact fin (w181530 p hE H hF hc hh w767044 hg hg0 hN hW hrel hv')
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hx0) hϖ
  refine key n 1 A (ev B) L.one_mem (fun m => ⟨w748681 m, hA m⟩) (hinv B hB hB0) (w847921 B hB hB0)
    ?_ ?_
  · rw [map_one, one_mul]
  · rw [one_mul, norm_pow]; exact hn

end w894449

theorem w076745 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η) (t : F) (μ : PadicAlgCl p)
    (ht : t ∈ v807956 z c η) (hμ : μ ≠ 0)
    (w573381 : ∀ a ρ, w668408 c a ρ → H.v a ρ t ≤ H.v a ρ (algebraMap (PadicAlgCl p) F μ)) :
    t / algebraMap (PadicAlgCl p) F μ ∈ v807956 z c η := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := ht
  obtain ⟨L, ϖ, hϖ, hT, hdisc⟩ :=
    w894449.w141390 p (insert c (A.support.image A.coeff ∪ Φ.support.image Φ.coeff))
  have hmem : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m ∈ P.support, P.coeff m ∈ L) → ∀ m, P.coeff m ∈ L := by
    intro P hP m
    by_cases hm : m ∈ P.support
    · exact hP m hm
    · have h0 : P.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
      rw [h0]
      exact L.zero_mem
  exact w894449.w537273 p hE H hF L ϖ hϖ hdisc (hT c (Finset.mem_insert_self _ _))
    (hmem Φ fun m hm => hT _ (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))))
    A B (hmem A fun m hm => hT _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)))) hA hB hB0 hμ w573381

theorem w894449 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η)
    (hs : s ∈ v807956 z c η) {ν : PadicAlgCl p} (hν : ν ≠ 0) {k : ℕ} (hk : c = 0 → k = 0)
    (w573381 : ∀ a ρ, w668408 c a ρ → H.v a ρ s ≤ H.v a ρ (algebraMap (PadicAlgCl p) F ν * z ^ k)) :
    s / (algebraMap (PadicAlgCl p) F ν * z ^ k) ∈ v807956 z c η := by
  exact w515125 p hE H
    (fun t μ ht hμ hv' => w076745 p hE H hF t μ ht hμ hv') hs hν hk w573381

theorem w448094 {γ : Γ} (h0 : γ ≠ 0) (hl : w553964 γ = 0) :
    (w875373 γ = 0 → γ = 1) ∧ (0 < w875373 γ → γ < 1) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx : x = Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1,
      (ofLex (Multiplicative.toAdd x)).2)) := rfl
  simp only [w553964, w875373, h0, ↓reduceDIte, WithZero.unzero_coe] at hl ⊢
  constructor
  · intro ho
    rw [hx, hl, show (ofLex (Multiplicative.toAdd x)).2 = 0 by omega]
    rfl
  · intro ho
    rw [hx, hl, ← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt,
      show (0 : ℝ ×ₗ ℤ) = toLex (0, 0) from rfl, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨rfl, by simp only; omega⟩

theorem w963760 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c)
    {a : PadicAlgCl p} (ha : w231743 c a) :
    (∀ t : PadicAlgCl p, t ≠ 0 → H.u a (algebraMap (PadicAlgCl p) F t) = 1) ∧
      H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
  obtain ⟨⟨hlg, w088828⟩, h1⟩ := H.place a ha
  refine ⟨fun t ht => (w448094 ?_ (hlg _)).1 (w088828 t),
    (w448094 ?_ (hlg _)).2 (by omega)⟩
  · rw [Ne, Valuation.zero_iff]
    exact (_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr ht
  · intro h
    rw [h] at h1
    simp [w875373] at h1

theorem w250601 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c)
    {a : PadicAlgCl p} (ha : w231743 c a) (R : (PadicAlgCl p)[X]) :
    H.u a (aeval z R) ≤ 1 ∧ (R.eval a = 0 → H.u a (aeval z R) < 1) ∧
      (R.eval a ≠ 0 → H.u a (aeval z R) = 1) := by
  obtain ⟨hc, hza⟩ := w963760 H ha
  have w005232 : ∀ t, H.u a (algebraMap (PadicAlgCl p) F t) ≤ 1 := fun t => by
    by_cases ht : t = 0
    · simp [ht]
    · exact (hc t ht).le
  have w922698 : H.u a z ≤ 1 := by
    calc H.u a z = H.u a ((z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F a) := by
          rw [sub_add_cancel]
      _ ≤ 1 := (Valuation.map_add _ _ _).trans (max_le hza.le (w005232 a))
  have hle : ∀ S : (PadicAlgCl p)[X], H.u a (aeval z S) ≤ 1 := fun S => by
    induction S using Polynomial.induction_on' with
    | add S T hS hT => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hS hT)
    | monomial n t =>
      rw [aeval_monomial, map_mul, map_pow]
      exact mul_le_one' (w005232 t) (pow_le_one' w922698 n)
  have hlt : ∀ S : (PadicAlgCl p)[X],
      H.u a ((z - algebraMap (PadicAlgCl p) F a) * aeval z S) < 1 := fun S => by
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le hza (hle S)
  refine ⟨hle R, fun hr => ?_, fun hr => ?_⟩
  · have e := congrArg (aeval z) (mul_divByMonic_eq_iff_isRoot.mpr hr)
    simp only [map_mul, map_sub, aeval_X, aeval_C] at e
    rw [← e]
    exact hlt _
  · have hS : (R - C (R.eval a)).IsRoot a := by simp [IsRoot]
    have e0 := congrArg (aeval z) (mul_divByMonic_eq_iff_isRoot.mpr hS)
    simp only [map_mul, map_sub, aeval_X, aeval_C] at e0
    have e : aeval z R = algebraMap (PadicAlgCl p) F (R.eval a) +
        (z - algebraMap (PadicAlgCl p) F a) * aeval z ((R - C (R.eval a)) /ₘ (X - C a)) := by
      rw [e0]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _ ?_, hc _ hr]
    rw [hc _ hr]
    exact hlt _

theorem w005350 {K F : Type} [Field K] [Field F] [Algebra K F] {z : F}
    (hz : Transcendental K z) {P Q : K[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ P' Q' : K[X], IsCoprime P' Q' ∧ P' ≠ 0 ∧ Q' ≠ 0 ∧
      aeval z Q' / aeval z P' = aeval z Q / aeval z P := by
  have w579870 : GCDMonoid.gcd P Q ≠ 0 := gcd_ne_zero_of_right hQ
  have w188036 := EuclideanDomain.mul_div_cancel' w579870 (gcd_dvd_left P Q)
  have w137746 := EuclideanDomain.mul_div_cancel' w579870 (gcd_dvd_right P Q)
  have hP' : P / GCDMonoid.gcd P Q ≠ 0 := by
    intro h; rw [h, mul_zero] at w188036; exact hP w188036.symm
  have hQ' : Q / GCDMonoid.gcd P Q ≠ 0 := by
    intro h; rw [h, mul_zero] at w137746; exact hQ w137746.symm
  have ha : aeval z (GCDMonoid.gcd P Q) ≠ 0 := fun h => w579870 (transcendental_iff.mp hz _ h)
  refine ⟨_, _, isCoprime_div_gcd_div_gcd hQ, hP', hQ', ?_⟩
  have e1 := congrArg (aeval z) w188036
  have e2 := congrArg (aeval z) w137746
  rw [map_mul] at e1 e2
  rw [← e1, ← e2, mul_div_mul_left _ _ ha]

theorem w023908 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) (n : ℕ) : z ^ n ∈ v807956 z c η := by
  refine ⟨MvPolynomial.X 0 ^ n, 1, fun m => ?_, fun m => ?_, by simp, by simp⟩
  · rw [MvPolynomial.coeff_X_pow]; split_ifs <;> simp
  · rw [MvPolynomial.coeff_one]; split_ifs <;> simp

theorem w366648 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η)
    (hs : s ∈ v807956 z c η) (h0 : s ≠ 0) (hu : ∀ a, w231743 c a → H.u a s = 1) :
    ∃ (ν : PadicAlgCl p) (k m : ℕ), ν ≠ 0 ∧
      s * z ^ k / (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ v807956 z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m / (s * z ^ k) ∈ v807956 z c η := by
  have hz : ∀ P : (PadicAlgCl p)[X], P ≠ 0 → aeval z P ≠ 0 := fun P hP h0 =>
    hP (transcendental_iff.mp hE.free P h0)
  have w333658 : z ≠ 0 := by simpa using hz X X_ne_zero
  obtain ⟨ρ, hρ⟩ := w540710 p c hE.thin
  obtain ⟨P0, w828684, w961853, hu0⟩ := H.split s h0
  have w966046 : s * aeval z w828684 / aeval z P0 ≠ 0 := by
    intro h
    have h1 := w961853 0 ρ hρ
    rw [h, zero_sub, Valuation.map_neg, Valuation.map_one] at h1
    exact lt_irrefl _ h1
  have hP0 : P0 ≠ 0 := by rintro rfl; simp at w966046
  have w307765 : w828684 ≠ 0 := by rintro rfl; simp at w966046
  obtain ⟨P, Q, hPQ, hP, hQ, he⟩ := w005350 hE.free hP0 w307765
  have hX : s * aeval z Q / aeval z P = s * aeval z w828684 / aeval z P0 := by
    rw [mul_div_assoc, mul_div_assoc, he]
  rw [← hX] at w961853 hu0
  have w138866 := hz P hP
  have w500641 := hz Q hQ
  have w011359 : ∀ a, w231743 c a → H.u a (aeval z Q) = H.u a (aeval z P) := by
    intro a ha
    obtain ⟨t, ht, h1⟩ := hu0 a ha
    have w038255 : (1 + t : PadicAlgCl p) ≠ 0 := by
      intro h
      have h2 : t = -1 := by linear_combination h
      rw [h2, norm_neg, norm_one] at ht
      exact lt_irrefl _ ht
    have hX1 : H.u a (s * aeval z Q / aeval z P) = 1 := by
      have e : s * aeval z Q / aeval z P = algebraMap (PadicAlgCl p) F (1 + t) +
          (s * aeval z Q / aeval z P - 1 - algebraMap (PadicAlgCl p) F t) := by
        rw [map_add, map_one]; ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_]
      · exact (w963760 H ha).1 _ w038255
      · rwa [(w963760 H ha).1 _ w038255]
    rw [map_div₀, map_mul, hu a ha, one_mul, div_eq_one_iff_eq] at hX1
    · exact hX1
    · rwa [Ne, Valuation.zero_iff]
  have w432456 : ∀ a, w231743 c a → P.eval a = 0 → Q.eval a = 0 → False := by
    intro a _ hPa hQa
    obtain ⟨A, B, hAB⟩ := hPQ
    have h2 := congrArg (eval a) hAB
    simp [hPa, hQa] at h2
  have w518737 : ∀ a, w231743 c a → P.eval a ≠ 0 := by
    intro a ha hPa
    have h1 := (w250601 H ha P).2.1 hPa
    rw [← w011359 a ha] at h1
    refine w432456 a ha hPa (by_contra fun hQa => ?_)
    rw [(w250601 H ha Q).2.2 hQa] at h1
    exact lt_irrefl _ h1
  have w655215 : ∀ a, w231743 c a → Q.eval a ≠ 0 := by
    intro a ha hQa
    have h1 := (w250601 H ha Q).2.1 hQa
    rw [w011359 a ha] at h1
    refine w432456 a ha (by_contra fun hPa => ?_) hQa
    rw [(w250601 H ha P).2.2 hPa] at h1
    exact lt_irrefl _ h1
  obtain ⟨w932104, w717005, w250107, w780938, hP1, hP2⟩ := w556386 p hE hP w518737
  obtain ⟨w213851, mQ, w744605, w710219, w146387, w376242⟩ := w556386 p hE hQ w655215
  have w003307 : algebraMap (PadicAlgCl p) F w932104 * z ^ w717005 ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr w250107) (pow_ne_zero _ w333658)
  have w068227 : algebraMap (PadicAlgCl p) F w213851 * z ^ mQ ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr w744605) (pow_ne_zero _ w333658)
  have hν : w932104 / w213851 ≠ 0 := div_ne_zero w250107 w744605
  have hN : algebraMap (PadicAlgCl p) F (w932104 / w213851) * z ^ w717005 ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr hν) (pow_ne_zero _ w333658)
  have hv1 : ∀ g, g ≠ 0 → g ∈ v807956 z c η → g⁻¹ ∈ v807956 z c η → ∀ a ρ, w668408 c a ρ →
      H.v a ρ g = 1 := by
    intro g hg h1 h2 a ρ hA
    have a1 := (w649313 p hE H hF h1).1 a ρ hA
    have a2 := (w649313 p hE H hF h2).1 a ρ hA
    rw [map_inv₀] at a2
    exact le_antisymm a1 ((inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hg))).mp a2)
  have hY : s * z ^ mQ / (algebraMap (PadicAlgCl p) F (w932104 / w213851) * z ^ w717005) =
      s * aeval z Q / aeval z P * (aeval z P / (algebraMap (PadicAlgCl p) F w932104 * z ^ w717005)) *
        (algebraMap (PadicAlgCl p) F w213851 * z ^ mQ / aeval z Q) := by
    have w554307 : algebraMap (PadicAlgCl p) F w213851 ≠ 0 := (_root_.map_ne_zero _).mpr w744605
    have w094573 : algebraMap (PadicAlgCl p) F w932104 ≠ 0 := (_root_.map_ne_zero _).mpr w250107
    rw [map_div₀]
    field_simp
  have w722820 : ∀ a ρ, w668408 c a ρ →
      H.v a ρ (s * z ^ mQ / (algebraMap (PadicAlgCl p) F (w932104 / w213851) * z ^ w717005)) = 1 := by
    intro a ρ hA
    have hX1 : H.v a ρ (s * aeval z Q / aeval z P) = 1 := by
      have e : s * aeval z Q / aeval z P = (s * aeval z Q / aeval z P - 1) + 1 := by ring
      rw [e, Valuation.map_add_eq_of_lt_right _ ?_, Valuation.map_one]
      rw [Valuation.map_one]
      exact w961853 a ρ hA
    rw [hY, map_mul, map_mul, hX1,
      hv1 _ (div_ne_zero w138866 w003307) hP1 (by rw [inv_div]; exact hP2) a ρ hA,
      hv1 _ (div_ne_zero w068227 w500641) w376242 (by rw [inv_div]; exact w146387) a ρ hA, one_mul, one_mul]
  have hs' : s * z ^ mQ ∈ v807956 z c η := w072307 p hs (w023908 z η c mQ)
  have w660186 := w894449 p hE H hF hs' hν w780938 (fun a ρ hA => by
    rw [show s * z ^ mQ = s * z ^ mQ / (algebraMap (PadicAlgCl p) F (w932104 / w213851) * z ^ w717005) *
        (algebraMap (PadicAlgCl p) F (w932104 / w213851) * z ^ w717005) from (div_mul_cancel₀ _ hN).symm,
      map_mul, w722820 a ρ hA, one_mul])
  refine ⟨w932104 / w213851, mQ, w717005, hν, w660186, ?_⟩
  have hinv := w737448 p hE H hF w660186 hρ (w722820 0 ρ hρ)
  rwa [inv_div] at hinv

theorem w875595 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : w875373 (γ * δ) = w875373 γ + w875373 δ := by
  obtain ⟨x, rfl⟩ : ∃ x : Multiplicative (ℝ ×ₗ ℤ), (x : Γ) = γ := ⟨_, WithZero.coe_unzero hγ⟩
  obtain ⟨y, rfl⟩ : ∃ y : Multiplicative (ℝ ×ₗ ℤ), (y : Γ) = δ := ⟨_, WithZero.coe_unzero hδ⟩
  rw [← WithZero.coe_mul]
  simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem w029384 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : w875373 (γ / δ) = w875373 γ - w875373 δ := by
  have h := w875595 (div_ne_zero hγ hδ) hδ
  rw [div_mul_cancel₀ γ hδ] at h
  omega

theorem w682108 {γ : Γ} (h0 : γ ≠ 0) (hl : w553964 γ = 0) :
    (γ ≤ 1 ↔ 0 ≤ w875373 γ) ∧ (γ = 1 ↔ w875373 γ = 0) := by
  obtain ⟨x, rfl⟩ : ∃ x : Multiplicative (ℝ ×ₗ ℤ), (x : Γ) = γ := ⟨_, WithZero.coe_unzero h0⟩
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_le_coe, WithZero.coe_inj, ← Multiplicative.toAdd_le,
    toAdd_one, ← toAdd_eq_zero]
  generalize Multiplicative.toAdd x = q at hl ⊢
  rw [Prod.Lex.le_iff]
  obtain ⟨⟨r, n⟩, rfl⟩ : ∃ w : ℝ × ℤ, toLex w = q := ⟨ofLex q, rfl⟩
  simp only [ofLex_toLex] at hl ⊢
  subst hl
  constructor
  · simp
  · constructor
    · intro h
      have h2 := congrArg (fun q => (ofLex q).2) h
      simp only [ofLex_toLex, ofLex_zero, Prod.snd_zero] at h2
      simp [h2]
    · intro h
      have : n = 0 := by omega
      subst this; rfl

theorem w616691 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c)
    {b t : PadicAlgCl p} (hb : w231743 c b) (ht : t ≠ b) :
    H.u b (z - algebraMap (PadicAlgCl p) F t) = 1 := by
  have hP := H.place b hb
  have h1 : H.u b (algebraMap (PadicAlgCl p) F (b - t)) = 1 := by
    have w713276 : algebraMap (PadicAlgCl p) F (b - t) ≠ 0 := by
      simpa [sub_eq_zero] using ht.symm
    exact (w682108 ((Valuation.ne_zero_iff _).mpr w713276) (hP.1.1 _)).2.mpr (hP.1.2 _)
  have h2 : H.u b (z - algebraMap (PadicAlgCl p) F b) < 1 := by
    have w088828 := hP.2
    have w713276 : H.u b (z - algebraMap (PadicAlgCl p) F b) ≠ 0 := by
      intro h; rw [h] at w088828; simp [w875373] at w088828
    have hl := w682108 w713276 (hP.1.1 _)
    refine lt_of_le_of_ne (hl.1.mpr (by omega)) ?_
    intro h; have := hl.2.mp h; omega
  have e : z - algebraMap (PadicAlgCl p) F t =
      (z - algebraMap (PadicAlgCl p) F b) + algebraMap (PadicAlgCl p) F (b - t) := by
    rw [map_sub]; ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [h1]; exact h2), h1]

theorem w777265 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η)
    (n : ℕ) : ∀ (s : F) (T : Finset (PadicAlgCl p)), s ∈ v807956 z c η → s ≠ 0 → (∀ b ∈ T, w231743 c b) →
      (∀ b, w231743 c b → w875373 (H.u b s) ≠ 0 → b ∈ T) → ∑ b ∈ T, (w875373 (H.u b s)).toNat = n →
      ∃ (P : (PadicAlgCl p)[X]) (k : ℕ), P ≠ 0 ∧ s * z ^ k / aeval z P ∈ v807956 z c η ∧
        aeval z P / (s * z ^ k) ∈ v807956 z c η := by
  have hz : ∀ P : (PadicAlgCl p)[X], P ≠ 0 → aeval z P ≠ 0 := fun P hP h0 =>
    hP (transcendental_iff.mp hE.free P h0)
  have w333658 : z ≠ 0 := by simpa using hz X X_ne_zero
  induction n with
  | zero =>
    intro s T hs h0 _ hT hn
    have hu : ∀ a, w231743 c a → H.u a s = 1 := by
      intro a ha
      have hl := w682108 ((Valuation.ne_zero_iff _).mpr h0) ((H.place a ha).1.1 s)
      have hle := hl.1.mp ((w649313 p hE H hF hs).2 a ha)
      refine hl.2.mpr ?_
      by_contra w088828
      have := (Finset.sum_eq_zero_iff.mp hn) a (hT a ha w088828)
      omega
    obtain ⟨ν, k, m, hν, h1, h2⟩ := w366648 p hE H hF hs h0 hu
    have e : aeval z (C ν * X ^ m) = algebraMap (PadicAlgCl p) F ν * z ^ m := by simp
    refine ⟨C ν * X ^ m, k, by simp [hν], ?_, ?_⟩
    · rw [e]; exact h1
    · rw [e]; exact h2
  | succ n ih =>
    intro s T hs h0 hTi hT hn
    obtain ⟨a, w404379, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [hn]; omega : ∑ b ∈ T, (w875373 (H.u b s)).toNat ≠ 0)
    have ha := hTi a w404379
    have hla := w682108 ((Valuation.ne_zero_iff _).mpr h0) ((H.place a ha).1.1 s)
    have w088828 : 0 < w875373 (H.u a s) := by
      have := hla.1.mp ((w649313 p hE H hF hs).2 a ha); omega
    have hlt : H.u a s < 1 := lt_of_le_of_ne ((w649313 p hE H hF hs).2 a ha)
      (fun h => by have := hla.2.mp h; omega)
    have hza : z - algebraMap (PadicAlgCl p) F a ≠ 0 := by
      simpa using hz (X - C a) (X_sub_C_ne_zero a)
    set e : ℕ := if c = 0 then 0 else 1 with he
    have hwe : (if c = 0 then 1 else z) = z ^ e := by
      rw [he]; split_ifs <;> simp
    set s' := s * (if c = 0 then 1 else z) / (z - algebraMap (PadicAlgCl p) F a) with hs'
    have w460781 : s' ∈ v807956 z c η := w082765 p hE H hF hs ha hlt
    have w782775 : s' ≠ 0 := by
      rw [hs', hwe]; exact div_ne_zero (mul_ne_zero h0 (pow_ne_zero _ w333658)) hza
    have hw : ∀ b, w231743 c b → H.u b (if c = 0 then 1 else z) = 1 := by
      intro b hb
      split_ifs with hc
      · exact map_one _
      · have w055743 : (0 : PadicAlgCl p) ≠ b := by
          rintro rfl; rcases hb.2 with h | h
          · exact hc h
          · rw [norm_zero] at h; linarith [norm_nonneg c]
        simpa using w616691 p H hb w055743
    have hu' : ∀ b, w231743 c b → H.u b s' =
        H.u b s / H.u b (z - algebraMap (PadicAlgCl p) F a) := by
      intro b hb; rw [hs', map_div₀, map_mul, hw b hb, mul_one]
    have w077111 : ∀ b, w231743 c b → b ≠ a → w875373 (H.u b s') = w875373 (H.u b s) := by
      intro b hb hba
      rw [hu' b hb, w616691 p H hb (Ne.symm hba), div_one]
    have hat : w875373 (H.u a s') = w875373 (H.u a s) - 1 := by
      rw [hu' a ha, w029384 ((Valuation.ne_zero_iff _).mpr h0)
        ((Valuation.ne_zero_iff _).mpr hza), (H.place a ha).2]
    obtain ⟨P', k', hP', h1, h2⟩ := ih s' T w460781 w782775 hTi (by
      intro b hb w055743
      by_cases hba : b = a
      · rw [hba]; exact w404379
      · exact hT b hb (by rwa [w077111 b hb hba] at w055743)) (by
      have hsum := Finset.add_sum_erase T (fun b => (w875373 (H.u b s)).toNat) w404379
      have hsum' := Finset.add_sum_erase T (fun b => (w875373 (H.u b s')).toNat) w404379
      have hcong : ∑ b ∈ T.erase a, (w875373 (H.u b s')).toNat =
          ∑ b ∈ T.erase a, (w875373 (H.u b s)).toNat := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [w077111 b (hTi b (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb)]
      rw [hat] at hsum'
      omega)
    have w535245 := hz P' hP'
    refine ⟨(X - C a) * P', k' + e, mul_ne_zero (X_sub_C_ne_zero a) hP', ?_, ?_⟩
    · convert h1 using 1
      rw [hs', hwe, map_mul, map_sub, aeval_X, aeval_C]
      field_simp
      ring
    · convert h2 using 1
      rw [hs', hwe, map_mul, map_sub, aeval_X, aeval_C]
      field_simp
      ring

theorem w883090 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : v961944 z c η Φ) (H : v930451 D z c) (hF : H.w077896 η)
    (hs : s ∈ v807956 z c η) (h0 : s ≠ 0) :
    ∃ (P : (PadicAlgCl p)[X]) (k : ℕ), P ≠ 0 ∧ s * z ^ k / aeval z P ∈ v807956 z c η ∧
      aeval z P / (s * z ^ k) ∈ v807956 z c η := by
  exact w777265 p hE H hF _ s (w013253 p hE H hF h0).toFinset hs h0
    (fun b hb => ((Set.Finite.mem_toFinset _).mp hb).1)
    (fun b hb w088828 => (Set.Finite.mem_toFinset _).mpr ⟨hb, w088828⟩) rfl

end w427570

theorem w320064 : w818099 := by
  unfold w818099 Over
  intro p _ F _ _ D z c η Φ hE H hF
  unfold w440473
  intro g hg
  obtain ⟨κ, s, t, hs, ht, w846707, rfl⟩ := w427570.w797859 p hE g
  have hκ : κ ≠ 0 := by rintro rfl; simp at hg
  have hs0 : s ≠ 0 := by rintro rfl; simp at hg
  have w306972 : algebraMap (PadicAlgCl p) F κ ≠ 0 := by simpa using hκ
  obtain ⟨Ps, w076561, hPs, h1, h2⟩ := w427570.w883090 p hE H hF hs hs0
  obtain ⟨w300491, kt, w462405, h3, h4⟩ := w427570.w883090 p hE H hF ht w846707
  have hz : ∀ P : (PadicAlgCl p)[X], P ≠ 0 → aeval z P ≠ 0 := fun P hP h0 =>
    hP (transcendental_iff.mp hE.free P h0)
  have w333658 : z ≠ 0 := by simpa using hz X X_ne_zero
  have hzs : aeval z Ps ≠ 0 := hz Ps hPs
  have hzt : aeval z w300491 ≠ 0 := hz w300491 w462405
  set P0 : (PadicAlgCl p)[X] := C κ * Ps * X ^ kt with hP0
  set w828684 : (PadicAlgCl p)[X] := w300491 * X ^ w076561 with w307765
  have w395377 : P0 ≠ 0 := by simp [hP0, hκ, hPs]
  have w704831 : w828684 ≠ 0 := by simp [w307765, w462405]
  have w579870 : GCDMonoid.gcd P0 w828684 ≠ 0 := gcd_ne_zero_of_right w704831
  have w188036 := EuclideanDomain.mul_div_cancel' w579870 (gcd_dvd_left P0 w828684)
  have w137746 := EuclideanDomain.mul_div_cancel' w579870 (gcd_dvd_right P0 w828684)
  have hP : P0 / GCDMonoid.gcd P0 w828684 ≠ 0 := by
    intro h; rw [h, mul_zero] at w188036; exact w395377 w188036.symm
  have hQ : w828684 / GCDMonoid.gcd P0 w828684 ≠ 0 := by
    intro h; rw [h, mul_zero] at w137746; exact w704831 w137746.symm
  have ha := hz _ w579870
  have e1 := congrArg (aeval z) w188036
  have e2 := congrArg (aeval z) w137746
  simp only [map_mul, hP0, w307765, aeval_C, map_pow, aeval_X] at e1 e2
  have f670928 : aeval z (P0 / GCDMonoid.gcd P0 w828684) = algebraMap (PadicAlgCl p) F κ * aeval z Ps * z ^ kt /
      aeval z (GCDMonoid.gcd P0 w828684) := by
    rw [eq_div_iff ha, mul_comm]; exact e1
  have eq : aeval z (w828684 / GCDMonoid.gcd P0 w828684) = aeval z w300491 * z ^ w076561 / aeval z (GCDMonoid.gcd P0 w828684) := by
    rw [eq_div_iff ha, mul_comm]; exact e2
  refine ⟨P0 / GCDMonoid.gcd P0 w828684, w828684 / GCDMonoid.gcd P0 w828684, isCoprime_div_gcd_div_gcd w704831, hP, hQ,
    ?_, ?_⟩
  · convert w427570.w072307 p h1 h4 using 1
    rw [f670928, eq]
    field_simp
  · convert w427570.w072307 p h2 h3 using 1
    rw [f670928, eq]
    field_simp

end w439130.w057554
