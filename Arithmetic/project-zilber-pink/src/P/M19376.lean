import Mathlib
import P.M71291

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.deprecated false
noncomputable section

namespace w581521.v169275
open w581521.w397618 w581521.w397618.w534253

section w775150
variable (V : ValuationSubring ℂ)

theorem w387475 (n : ℤ) : V.valuation (n : ℂ) ≤ 1 :=
  (V.valuation_le_one_iff _).2 (intCast_mem V n)

theorem w227834 {p : ℕ} (w573381 : V.valuation (p : ℂ) < 1) (hp : p.Prime) (n : ℕ) (hn : ¬ p ∣ n) :
    V.valuation (n : ℂ) = 1 := by
  have hc : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hn
  obtain ⟨x, y, hxy⟩ : IsCoprime (p : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.2 hc
  refine le_antisymm (by simpa using w387475 V n) ?_
  by_contra h
  push Not at h
  have h1 : ((x : ℂ) * (p : ℂ) + (y : ℂ) * (n : ℂ)) = 1 := by exact_mod_cast hxy
  have h2 : V.valuation ((x : ℂ) * (p : ℂ) + (y : ℂ) * (n : ℂ)) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]
      calc V.valuation (x : ℂ) * V.valuation (p : ℂ) ≤ 1 * V.valuation (p : ℂ) :=
            mul_le_mul_of_nonneg_right (w387475 V x) zero_le
        _ < 1 := by rw [one_mul]; exact w573381
    · rw [map_mul]
      calc V.valuation (y : ℂ) * V.valuation (n : ℂ) ≤ 1 * V.valuation (n : ℂ) :=
            mul_le_mul_of_nonneg_right (w387475 V y) zero_le
        _ < 1 := by rw [one_mul]; exact h
  rw [h1, map_one] at h2
  exact lt_irrefl _ h2

theorem w307624 {p : ℕ} (w573381 : V.valuation (p : ℂ) < 1) (hp : p.Prime) (n : ℕ) (hn : n ≠ 0) :
    ∃ e : ℕ, V.valuation (n : ℂ) = V.valuation (p : ℂ) ^ e := by
  obtain ⟨e, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  refine ⟨e, ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, w227834 V w573381 hp n' hn', mul_one]

theorem w767050 {p : ℕ} (w573381 : V.valuation (p : ℂ) < 1) (hp : p.Prime) (n : ℤ) (hn : n ≠ 0) :
    ∃ e : ℕ, V.valuation (n : ℂ) = V.valuation (p : ℂ) ^ e := by
  obtain ⟨e, he⟩ := w307624 V w573381 hp n.natAbs (Int.natAbs_ne_zero.2 hn)
  refine ⟨e, ?_⟩
  rw [← he]
  rcases Int.natAbs_eq n with h | h
  · conv_lhs => rw [h]
    simp
  · conv_lhs => rw [h]
    simp

theorem w734860 {p : ℕ} (w573381 : V.valuation (p : ℂ) < 1) (hp : p.Prime) (q : ℚ) (hq : q ≠ 0) :
    ∃ m : ℤ, V.valuation (q : ℂ) = V.valuation (p : ℂ) ^ m := by
  have w710571 : V.valuation (p : ℂ) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  obtain ⟨a, ha⟩ := w767050 V w573381 hp q.num (Rat.num_ne_zero.2 hq)
  obtain ⟨b, hb⟩ := w307624 V w573381 hp q.den q.den_nz
  refine ⟨(a : ℤ) - b, ?_⟩
  rw [Rat.cast_def, map_div₀, ha, hb, zpow_sub₀ w710571, zpow_natCast, zpow_natCast]

theorem w040014 {s : Finset ℕ} {f : ℕ → ℂ} (h0 : ∑ i ∈ s, f i = 0) (h1 : ∃ i ∈ s, f i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ f i ≠ 0 ∧ V.valuation (f i) = V.valuation (f j) := by
  obtain ⟨k, hk, w715245⟩ := h1
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i => V.valuation (f i)) ⟨k, hk⟩
  have w713276 : V.valuation (f i₀) ≠ 0 := by
    intro h
    have h' := hmax k hk
    rw [h] at h'
    exact w715245 ((Valuation.zero_iff _).1 (le_antisymm h' zero_le))
  have w221895 : f i₀ ≠ 0 := fun h => w713276 (by rw [h, map_zero])
  have hex : ∃ j ∈ s.erase i₀, V.valuation (f j) = V.valuation (f i₀) := by
    by_contra hc
    push Not at hc
    have hlt : ∀ j ∈ s.erase i₀, V.valuation (f j) < V.valuation (f i₀) :=
      fun j hj => lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj)) (hc j hj)
    have hs := Valuation.map_sum_lt V.valuation w713276 hlt
    rw [← Finset.add_sum_erase s f hi₀] at h0
    have he : ∑ j ∈ s.erase i₀, f j = - f i₀ := by linear_combination h0
    rw [he, Valuation.map_neg] at hs
    exact lt_irrefl _ hs
  obtain ⟨j, hj, w173450⟩ := hex
  have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
  have hjs := Finset.mem_of_mem_erase hj
  rcases lt_or_gt_of_ne hji with h | h
  · exact ⟨j, hjs, i₀, hi₀, h, fun hz => w713276 (by rw [← w173450, hz, map_zero]), w173450⟩
  · exact ⟨i₀, hi₀, j, hjs, h, w221895, w173450.symm⟩

theorem w426989 {p : ℕ} (w573381 : V.valuation (p : ℂ) < 1) (hp : p.Prime) (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] (a : ℂ) (ha : a ∈ K) (ha0 : a ≠ 0) :
    ∃ m : ℤ, V.valuation a ^ (Module.finrank ℚ K).factorial = V.valuation (p : ℂ) ^ m := by
  have w710571 : V.valuation (p : ℂ) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hva : V.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  have w427263 : IsIntegral ℚ (⟨a, ha⟩ : K) := Algebra.IsIntegral.isIntegral _
  have hint : IsIntegral ℚ a := w427263.map (IsScalarTower.toAlgHom ℚ K ℂ)
  have w795580 : (minpoly ℚ a).natDegree ≤ Module.finrank ℚ K := by
    have h := minpoly.natDegree_le (A := ℚ) (⟨a, ha⟩ : K)
    rwa [← minpoly.algebraMap_eq (algebraMap K ℂ).injective] at h
  have hsum : ∑ i ∈ Finset.range ((minpoly ℚ a).natDegree + 1),
      (((minpoly ℚ a).coeff i : ℚ) : ℂ) * a ^ i = 0 := by
    have h := minpoly.aeval ℚ a
    rw [Polynomial.aeval_eq_sum_range] at h
    simpa [Algebra.smul_def] using h
  obtain ⟨i, hi, j, hj, hij, hfi, w107972⟩ := w040014 V hsum ⟨(minpoly ℚ a).natDegree,
    Finset.self_mem_range_succ _, by rw [(minpoly.monic hint).coeff_natDegree]; simp [ha0]⟩
  have hci : (minpoly ℚ a).coeff i ≠ 0 := fun h => hfi (by simp [h])
  have hcj : (minpoly ℚ a).coeff j ≠ 0 := by
    intro h
    apply hfi
    apply (Valuation.zero_iff V.valuation).1
    rw [w107972, h]
    simp
  obtain ⟨m768693, hmi⟩ := w734860 V w573381 hp _ hci
  obtain ⟨w353001, w242643⟩ := w734860 V w573381 hp _ hcj
  have w061180 : j ≤ (minpoly ℚ a).natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have key : V.valuation a ^ (j - i) = V.valuation (p : ℂ) ^ (m768693 - w353001) := by
    rw [map_mul, map_mul, map_pow, map_pow, hmi, w242643] at w107972
    have hj' : j = i + (j - i) := by omega
    rw [hj', pow_add] at w107972
    have e1 : V.valuation (p : ℂ) ^ w353001 * V.valuation a ^ i * V.valuation a ^ (j - i) =
        V.valuation (p : ℂ) ^ m768693 * V.valuation a ^ i := by
      rw [mul_assoc, ← w107972]
    rw [zpow_sub₀ w710571, eq_div_iff (zpow_ne_zero _ w710571)]
    apply mul_right_cancel₀ (pow_ne_zero i hva)
    rw [← e1]
    ac_rfl
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (by omega : 0 < j - i) (by omega : j - i ≤ Module.finrank ℚ K)
  refine ⟨(m768693 - w353001) * c, ?_⟩
  rw [hc, pow_mul, key, ← zpow_natCast, ← zpow_mul]

theorem w565791 {p : ℕ} (w573381 : V.valuation (p : ℂ) < 1) (hp : p.Prime) (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] :
    ∃ π ∈ K, π ≠ 0 ∧ V.valuation π < 1 ∧ ∀ a ∈ K, V.valuation a < 1 → V.valuation a ≤ V.valuation π := by
  classical
  have w710571 : V.valuation (p : ℂ) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hD : 0 < (Module.finrank ℚ K).factorial := Nat.factorial_pos _
  have w859421 : (p : ℂ) ∈ K := by simpa using K.algebraMap_mem (p : ℚ)
  have ex : ∃ n : ℕ, 0 < n ∧ ∃ a ∈ K, a ≠ 0 ∧ V.valuation a < 1 ∧
      V.valuation a ^ (Module.finrank ℚ K).factorial = V.valuation (p : ℂ) ^ (n : ℤ) :=
    ⟨_, hD, p, w859421, Nat.cast_ne_zero.2 hp.ne_zero, w573381, by rw [zpow_natCast]⟩
  obtain ⟨-, π, w485110, w452736, w237831, w606562⟩ := Nat.find_spec ex
  refine ⟨π, w485110, w452736, w237831, fun a haK w350689 => ?_⟩
  by_cases ha0 : a = 0
  · rw [ha0, map_zero]; exact zero_le
  obtain ⟨m, hm⟩ := w426989 V w573381 hp K a haK ha0
  have hm0 : 0 < m := by
    by_contra hc
    push Not at hc
    have h1 : 1 ≤ V.valuation (p : ℂ) ^ m :=
      one_le_zpow_of_nonpos₀ (zero_lt_iff.2 w710571) w573381.le hc
    have h2 : V.valuation a ^ (Module.finrank ℚ K).factorial < 1 := pow_lt_one₀ zero_le w350689 hD.ne'
    rw [hm] at h2
    exact absurd h1 (not_le.2 h2)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm0.le
  have hn : 0 < n := by exact_mod_cast hm0
  have hle : Nat.find ex ≤ n := Nat.find_min' ex ⟨hn, a, haK, ha0, w350689, hm⟩
  have hD' : V.valuation a ^ (Module.finrank ℚ K).factorial ≤ V.valuation π ^ (Module.finrank ℚ K).factorial := by
    rw [hm, w606562]
    exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 w710571) w573381.le (by exact_mod_cast hle)
  exact (pow_le_pow_iff_left₀ zero_le zero_le hD.ne').1 hD'

theorem w061262 (T : w534253) {K K' : IntermediateField ℚ ℂ} (h : K ≤ K') (u : Set T.R) :
    w925012 T K u ≤ w925012 T K' u := by
  apply Subfield.closure_mono
  apply Set.image_mono
  apply Set.union_subset_union_left
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨b, ?_, rfl⟩
  simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf] at hb ⊢
  exact ⟨hb.1, h hb.2⟩

theorem w096569 (T : w534253) (u : Set T.R) (y : T.Ω) (hy : y ∈ w925012 T ⊤ u) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ y ∈ w925012 T K u := by
  let ι' := {K : IntermediateField ℚ ℂ // FiniteDimensional ℚ K}
  have hdir : Directed (· ≤ ·) (fun K : ι' => w925012 T K.1 u) := by
    intro K1 K2
    have := K1.2
    have := K2.2
    exact ⟨⟨K1.1 ⊔ K2.1, inferInstance⟩, w061262 T le_sup_left u, w061262 T le_sup_right u⟩
  have hle : w925012 T ⊤ u ≤ ⨆ K : ι', w925012 T K.1 u := by
    apply Subfield.closure_le.2
    rintro _ ⟨c, hc, rfl⟩
    rcases hc with hc | hc
    · obtain ⟨b, -, rfl⟩ := hc
      have hb : IsAlgebraic ℚ (b : ℂ) := mem_algebraicClosure_iff.1 b.2
      have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(b : ℂ)}) :=
        IntermediateField.adjoin.finiteDimensional hb.isIntegral
      refine (le_iSup (fun K : ι' => w925012 T K.1 u) ⟨IntermediateField.adjoin ℚ {(b : ℂ)}, inferInstance⟩)
        (Subfield.subset_closure ⟨algebraMap w340002 T.R b, Or.inl ⟨b, ?_, rfl⟩, rfl⟩)
      simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf]
      exact ⟨ValuationSubring.mem_top _, IntermediateField.mem_adjoin_simple_self ℚ (b : ℂ)⟩
    · exact (le_iSup (fun K : ι' => w925012 T K.1 u) ⟨⊥, inferInstance⟩)
        (Subfield.subset_closure ⟨c, Or.inr hc, rfl⟩)
  have : Nonempty ι' := ⟨⟨⊥, inferInstance⟩⟩
  obtain ⟨K, hK⟩ := (Subfield.mem_iSup_of_directed hdir).1 (hle hy)
  exact ⟨K.1, K.2, hK⟩

theorem w310350 (T : w534253) (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀] (r : ℕ)
    (u : Fin r → Set T.R) (y : Fin r → T.Ω) (hy : ∀ i, y i ∈ w925012 T ⊤ (u i)) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ K₀ ≤ K ∧ ∀ i, y i ∈ w925012 T K (u i) := by
  choose w881715 hKs hy' using fun i => w096569 T (u i) (y i) (hy i)
  have : ∀ i, FiniteDimensional ℚ (w881715 i) := hKs
  refine ⟨K₀ ⊔ ⨆ i, w881715 i, inferInstance, le_sup_left, fun i => w061262 T ?_ _ (hy' i)⟩
  exact le_sup_of_le_right (le_iSup w881715 i)

theorem w735143 : ∀ (T : w534253) (V : ValuationSubring ℂ) (p : ℕ) P, p.Prime → V.valuation p < 1 → w435135 V P →
    ∀ (r : ℕ) (u : Fin r → Set T.R) (y : Fin r → T.Ω),
    (∀ i, y i ∈ w925012 T ⊤ (u i)) → ∃ K π, P K π ∧ ∀ i, y i ∈ w925012 T K (u i) := by
  intro T V p P hp w573381 hL r u y hy
  obtain ⟨K₀, hK₀, hP⟩ := hL
  have := hK₀
  obtain ⟨K, hK, w667098, w275887⟩ := w310350 T K₀ r u y hy
  have := hK
  obtain ⟨π, w485110, w452736, w237831, hπ⟩ := w565791 V w573381 hp K
  have w899444 : π ∈ w340002 := by
    have hi : IsIntegral ℚ (⟨π, w485110⟩ : K) := Algebra.IsIntegral.isIntegral _
    exact mem_algebraicClosure_iff'.2 (hi.map (IsScalarTower.toAlgHom ℚ K ℂ))
  refine ⟨K, ⟨π, w899444⟩, hP K w667098 hK ⟨π, w899444⟩ w485110 ?_ w237831 ?_, w275887⟩
  · intro h
    apply w452736
    simpa using congrArg Subtype.val h
  · intro a ha w350689
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hπ a ha w350689) zero_le

end w775150

section w325994
open w534253

theorem w780578 {T : w534253} (m : T.w558391) (V : ValuationSubring ℂ) {K : IntermediateField ℚ ℂ} (b : w340002)
    (hV : (b : ℂ) ∈ V) (hK : (b : ℂ) ∈ K) : algebraMap w340002 T.R b ∈ m.A V K :=
  Subring.subset_closure (Or.inl (Subring.mem_map.2 ⟨b, Subring.mem_comap.2 (Subring.mem_inf.2 ⟨hV, hK⟩), rfl⟩))

theorem w981944 {T : w534253} (m : T.w558391) (V : ValuationSubring ℂ) (w811721 : (m.v657442 V ⊤).IsPrime) (b : w340002)
    (hV : (b : ℂ) ∈ V) :
    (⟨algebraMap w340002 T.R b, w780578 m V b hV IntermediateField.mem_top⟩ : m.A V ⊤) ∈ m.v657442 V ⊤ ↔
      V.valuation (b : ℂ) < 1 := by
  constructor
  · intro h
    by_contra hc
    have h1 : V.valuation (b : ℂ) = 1 := le_antisymm ((V.valuation_le_one_iff _).2 hV) (not_lt.1 hc)
    have w055743 : b ≠ 0 := by
      rintro rfl
      simp at h1
    have hinv : ((b⁻¹ : w340002) : ℂ) ∈ V := by
      rw [← V.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀, h1, inv_one]
    apply w811721.ne_top
    rw [Ideal.eq_top_iff_one]
    have h2 := (m.v657442 V ⊤).mul_mem_left
      ⟨algebraMap w340002 T.R b⁻¹, w780578 m V _ hinv IntermediateField.mem_top⟩ h
    have e : (⟨algebraMap w340002 T.R b⁻¹, w780578 m V _ hinv IntermediateField.mem_top⟩ : m.A V ⊤) *
        ⟨algebraMap w340002 T.R b, w780578 m V b hV IntermediateField.mem_top⟩ = 1 := by
      apply Subtype.ext
      show algebraMap w340002 T.R b⁻¹ * algebraMap w340002 T.R b = 1
      rw [← map_mul, inv_mul_cancel₀ w055743, map_one]
    rwa [e] at h2
  · intro h
    exact Ideal.subset_span ⟨b, h, rfl⟩

theorem w079275 {T : w534253} (m : T.w558391) (V : ValuationSubring ℂ) (w811721 : (m.v657442 V ⊤).IsPrime)
    {w : ValuationSubring T.Ω} (hw : m.v878938 V w) (b : w340002) (hV : (b : ℂ) ∈ V) :
    w.valuation (T.ι (algebraMap w340002 T.R b)) ≤ 1 ∧
      (w.valuation (T.ι (algebraMap w340002 T.R b)) < 1 ↔ V.valuation (b : ℂ) < 1) := by
  obtain ⟨h1, h2⟩ := hw ⟨algebraMap w340002 T.R b, w780578 m V b hV IntermediateField.mem_top⟩
  exact ⟨(w.valuation_le_one_iff _).2 h1, h2.trans (w981944 m V w811721 b hV)⟩

theorem w862360 {T : w534253} (m : T.w558391) (V : ValuationSubring ℂ) (w811721 : (m.v657442 V ⊤).IsPrime)
    {w : ValuationSubring T.Ω} (hw : m.v878938 V w) (b : w340002) (hb : b ≠ 0) :
    (w.valuation (T.ι (algebraMap w340002 T.R b)) ≤ 1 ↔ V.valuation (b : ℂ) ≤ 1) ∧
      (w.valuation (T.ι (algebraMap w340002 T.R b)) < 1 ↔ V.valuation (b : ℂ) < 1) := by
  by_cases hV : V.valuation (b : ℂ) ≤ 1
  · obtain ⟨h1, h2⟩ := w079275 m V w811721 hw b ((V.valuation_le_one_iff _).1 hV)
    exact ⟨⟨fun _ => hV, fun _ => h1⟩, h2⟩
  · push Not at hV
    have w684189 : V.valuation ((b⁻¹ : w340002) : ℂ) < 1 := by
      rw [IntermediateField.coe_inv, map_inv₀]
      exact inv_lt_one_of_one_lt₀ hV
    obtain ⟨-, h2⟩ := w079275 m V w811721 hw b⁻¹ ((V.valuation_le_one_iff _).1 w684189.le)
    have hw1 := h2.2 w684189
    have w728137 : w.valuation (T.ι (algebraMap w340002 T.R b⁻¹)) * w.valuation (T.ι (algebraMap w340002 T.R b)) = 1 := by
      rw [← map_mul, ← map_mul, ← map_mul, inv_mul_cancel₀ hb, map_one, map_one, map_one]
    have hgt : 1 < w.valuation (T.ι (algebraMap w340002 T.R b)) := by
      by_contra hc
      push Not at hc
      have h3 : w.valuation (T.ι (algebraMap w340002 T.R b⁻¹)) * w.valuation (T.ι (algebraMap w340002 T.R b)) < 1 := by
        refine lt_of_le_of_lt ?_ hw1
        simpa using mul_le_mul_of_nonneg_left hc (zero_le : 0 ≤ w.valuation (T.ι (algebraMap w340002 T.R b⁻¹)))
      rw [w728137] at h3
      exact lt_irrefl _ h3
    exact ⟨⟨fun h => absurd h (not_le.2 hgt), fun h => absurd h (not_le.2 hV)⟩,
      ⟨fun h => absurd h (not_lt.2 hgt.le), fun h => absurd h (not_lt.2 hV.le)⟩⟩

def w704535 {T : w534253} (V : ValuationSubring ℂ) {S : Set T.R} (hS : LinearIndepOn w340002 id S) (x : T.R) : Prop :=
  ∃ hx : x ∈ Submodule.span w340002 (Set.range (fun y : S => id (y : T.R))),
    ∀ s, V.valuation ((((Module.Basis.span hS.linearIndependent).repr ⟨x, hx⟩ s : w340002)) : ℂ) < 1

theorem w687130 {T : w534253} (V : ValuationSubring ℂ) {S : Set T.R} (hS : LinearIndepOn w340002 id S) :
    w704535 V hS 0 := by
  refine ⟨zero_mem _, fun s => ?_⟩
  have e : (⟨0, zero_mem _⟩ : Submodule.span w340002 (Set.range (fun y : S => id (y : T.R)))) = 0 := rfl
  simp [e]

theorem w248790 {T : w534253} {V : ValuationSubring ℂ} {S : Set T.R} (hS : LinearIndepOn w340002 id S) {x y : T.R}
    (hx : w704535 V hS x) (hy : w704535 V hS y) : w704535 V hS (x + y) := by
  obtain ⟨hx, hx'⟩ := hx
  obtain ⟨hy, hy'⟩ := hy
  refine ⟨add_mem hx hy, fun s => ?_⟩
  have e : (⟨x + y, add_mem hx hy⟩ : Submodule.span w340002 (Set.range (fun y : S => id (y : T.R)))) =
      ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
  rw [e, map_add, Finsupp.add_apply, IntermediateField.coe_add]
  exact Valuation.map_add_lt _ (hx' s) (hy' s)

theorem w422920 {T : w534253} {V : ValuationSubring ℂ} {S : Set T.R} (hS : LinearIndepOn w340002 id S) {s : T.R}
    (hs : s ∈ S) (e : w340002) (he : V.valuation (e : ℂ) < 1) : w704535 V hS (e • s) := by
  classical
  have hmem : s ∈ Submodule.span w340002 (Set.range (fun y : S => id (y : T.R))) :=
    Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
  refine ⟨Submodule.smul_mem _ e hmem, fun j => ?_⟩
  have e1 : (⟨e • s, Submodule.smul_mem _ e hmem⟩ : Submodule.span w340002 (Set.range (fun y : S => id (y : T.R)))) =
      e • (Module.Basis.span hS.linearIndependent) ⟨s, hs⟩ := by
    rw [Module.Basis.span_apply]
    rfl
  rw [e1, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  split_ifs with h
  · rw [mul_one]; exact he
  · rw [mul_zero]; simp

theorem w064161 {T : w534253} (m : T.w558391) (V : ValuationSubring ℂ) {S : Set T.R} (hS : LinearIndepOn w340002 id S)
    (w278464 : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.w220534 V ⊤) S) {y : T.R} (hy : y ∈ m.A V ⊤) (e : w340002)
    (he : V.valuation (e : ℂ) < 1) : w704535 V hS (e • y) := by
  obtain ⟨F, t, htS, -, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.1 ((w278464 y).1 hy)
  rw [← hsum, Finset.smul_sum]
  refine Finset.sum_induction _ (w704535 V hS) (fun a b ha hb => w248790 hS ha hb) (w687130 V hS)
    (fun a ha => ?_)
  obtain ⟨d, hd, w418463⟩ := Subring.mem_map.1 (F a).2
  have w553822 : V.valuation (d : ℂ) ≤ 1 :=
    (V.valuation_le_one_iff _).2 (Subring.mem_inf.1 (Subring.mem_comap.1 hd)).1
  have e2 : e • (F a • a) = (e * d) • a := by
    rw [Subring.smul_def, smul_eq_mul, ← w418463, ← Algebra.smul_def, smul_smul]
  rw [e2]
  refine w422920 hS (htS ha) _ ?_
  rw [IntermediateField.coe_mul, map_mul]
  calc V.valuation (e : ℂ) * V.valuation (d : ℂ) ≤ V.valuation (e : ℂ) * 1 :=
        mul_le_mul_of_nonneg_left w553822 zero_le
    _ < 1 := by rwa [mul_one]

theorem w280168 {T : w534253} (m : T.w558391) (V : ValuationSubring ℂ) {S : Set T.R} (hS : LinearIndepOn w340002 id S)
    (w278464 : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.w220534 V ⊤) S) (x : m.A V ⊤) (hx : x ∈ m.v657442 V ⊤) :
    w704535 V hS x.1 := by
  change x ∈ Submodule.span (m.A V ⊤) _ at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, hxb⟩ := hx
    rw [hxb]
    have h := w064161 m V hS w278464 (one_mem _) b hb
    rwa [Algebra.smul_def, mul_one] at h
  | zero => exact w687130 V hS
  | add x y _ _ hx hy => exact w248790 hS hx hy
  | smul r x _ hx =>
    obtain ⟨hxW, hx'⟩ := hx
    have hrep := congrArg Subtype.val ((Module.Basis.span hS.linearIndependent).linearCombination_repr ⟨x.1, hxW⟩)
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at hrep
    have hx1 : x.1 = ∑ i ∈ ((Module.Basis.span hS.linearIndependent).repr ⟨x.1, hxW⟩).support,
        ((Module.Basis.span hS.linearIndependent).repr ⟨x.1, hxW⟩ i) • (i : T.R) := by
      refine hrep.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [Submodule.coe_smul, Module.Basis.span_apply]
      rfl
    show w704535 V hS (r.1 * x.1)
    rw [hx1, Finset.mul_sum]
    refine Finset.sum_induction _ (w704535 V hS) (fun a b ha hb => w248790 hS ha hb) (w687130 V hS)
      (fun i _ => ?_)
    rw [mul_smul_comm]
    exact w064161 m V hS w278464 (mul_mem r.2 ((w278464 _).2 (Submodule.subset_span i.2))) _ (hx' i)

theorem w631939 {T : w534253} (m : T.w558391) (V : ValuationSubring ℂ) (w811721 : (m.v657442 V ⊤).IsPrime) {S : Set T.R}
    (hS : LinearIndepOn w340002 id S) (w278464 : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.w220534 V ⊤) S)
    {K : IntermediateField ℚ ℂ} (w659806 : ∀ f, f ∈ m.A V K ↔ f ∈ Submodule.span (T.w220534 V K) S)
    (f : T.R) (hf : f ∈ m.A V K) (w029106 : f ≠ 0) :
    ∃ c : w340002, c ≠ 0 ∧ (c : ℂ) ∈ V ∧ (c : ℂ) ∈ K ∧ ∃ g ∈ m.A V K, ∃ hg : g ∈ m.A V ⊤,
      f = algebraMap w340002 T.R c * g ∧ (⟨g, hg⟩ : m.A V ⊤) ∉ m.v657442 V ⊤ := by
  classical
  obtain ⟨F, t, htS, -, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.1 ((w659806 f).1 hf)
  choose B hB w842139 using fun a => Subring.mem_map.1 (F a).2
  have w597032 : ∀ a, (B a : ℂ) ∈ V ∧ (B a : ℂ) ∈ K := fun a => Subring.mem_inf.1 (Subring.mem_comap.1 (hB a))
  have hsum' : ∑ a ∈ t, algebraMap w340002 T.R (B a) * a = f := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Subring.smul_def, smul_eq_mul, w842139]
  have ht : t.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact w029106 (by rw [← hsum']; simp)
  obtain ⟨a₀, ha₀, hmax⟩ := t.exists_max_image (fun a => V.valuation (B a : ℂ)) ht
  have w098429 : ∀ a ∈ t, V.valuation (B a : ℂ) ≤ V.valuation (B a₀ : ℂ) := hmax
  have hc0 : B a₀ ≠ 0 := by
    intro h0
    apply w029106
    rw [← hsum']
    refine Finset.sum_eq_zero fun a ha => ?_
    have h1 := w098429 a ha
    rw [h0] at h1
    have h3 : B a = 0 := by simpa using h1
    rw [h3, map_zero, zero_mul]
  have hq : ∀ a ∈ t, ((B a / B a₀ : w340002) : ℂ) ∈ V := by
    intro a ha
    rw [IntermediateField.coe_div, ← V.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (w098429 a ha) zero_le
  have w831309 : ∀ K' : IntermediateField ℚ ℂ, (∀ a ∈ t, ((B a / B a₀ : w340002) : ℂ) ∈ K') →
      ∑ a ∈ t, algebraMap w340002 T.R (B a / B a₀) * a ∈ Submodule.span (T.w220534 V K') S := by
    intro K' hK'
    refine Submodule.sum_mem _ fun a ha => ?_
    have hm : algebraMap w340002 T.R (B a / B a₀) ∈ T.w220534 V K' :=
      Subring.mem_map.2 ⟨B a / B a₀, Subring.mem_comap.2 (Subring.mem_inf.2 ⟨hq a ha, hK' a ha⟩), rfl⟩
    have e : algebraMap w340002 T.R (B a / B a₀) * a = (⟨_, hm⟩ : T.w220534 V K') • a := by
      rw [Subring.smul_def, smul_eq_mul]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (htS ha))
  have w333139 : ∑ a ∈ t, algebraMap w340002 T.R (B a / B a₀) * a ∈ m.A V K :=
    (w659806 _).2 (w831309 K fun a _ => by
      rw [IntermediateField.coe_div]; exact div_mem (w597032 a).2 (w597032 a₀).2)
  have w060250 : ∑ a ∈ t, algebraMap w340002 T.R (B a / B a₀) * a ∈ m.A V ⊤ :=
    (w278464 _).2 (w831309 ⊤ fun a _ => IntermediateField.mem_top)
  refine ⟨B a₀, hc0, (w597032 a₀).1, (w597032 a₀).2, _, w333139, w060250, ?_, ?_⟩
  · rw [Finset.mul_sum, ← hsum']
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : B a₀ * (B a / B a₀) = B a := by field_simp
    rw [← mul_assoc, ← map_mul, e]
  · intro w217862
    obtain ⟨hW, w387345⟩ := w280168 m V hS w278464 _ w217862
    have hlt := w387345 ⟨a₀, htS ha₀⟩
    have e1 : (⟨_, hW⟩ : Submodule.span w340002 (Set.range (fun y : S => id (y : T.R)))) =
        ∑ a ∈ t.attach, (B a.1 / B a₀) • (Module.Basis.span hS.linearIndependent) ⟨a.1, htS a.2⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, Module.Basis.span_apply, id, Algebra.smul_def]
      exact (Finset.sum_attach t (fun a => algebraMap w340002 T.R (B a / B a₀) * a)).symm
    rw [e1, map_sum] at hlt
    simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul] at hlt
    rw [Finset.sum_eq_single ⟨a₀, ha₀⟩] at hlt
    · rw [Finsupp.single_eq_same, mul_one, div_self hc0] at hlt
      simp at hlt
    · intro b _ hb
      rw [Finsupp.single_eq_of_ne, mul_zero]
      intro h
      apply hb
      exact Subtype.ext (congrArg Subtype.val h).symm
    · intro h
      exact absurd (Finset.mem_attach _ _) h

theorem w290783 {T : w534253} (m : T.w558391) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) (y : T.Ω)
    (hy : y ∈ w925012 T K (Set.range m.z)) :
    ∃ f ∈ m.A V K, ∃ g ∈ m.A V K, g ≠ 0 ∧ y = T.ι f / T.ι g := by
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have w713276 : ∀ g : T.R, g ≠ 0 → T.ι g ≠ 0 := fun g hg h => hg (hι (h.trans (map_zero _).symm))
  induction hy using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    rcases hc with hc | ⟨i, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := Subring.mem_map.1 (SetLike.mem_coe.1 hc)
      have w791419 : (b : ℂ) ∈ K := (Subring.mem_inf.1 (Subring.mem_comap.1 hb)).2
      by_cases w632953 : (b : ℂ) ∈ V
      · exact ⟨_, w780578 m V b w632953 w791419, 1, one_mem _, one_ne_zero, by rw [map_one, div_one]⟩
      · have w055743 : b ≠ 0 := by
          rintro rfl
          exact w632953 (by simp)
        have hinv : ((b⁻¹ : w340002) : ℂ) ∈ V := by
          rw [← V.valuation_le_one_iff, not_le] at w632953
          rw [← V.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀]
          exact (inv_lt_one_of_one_lt₀ w632953).le
        have w067448 : ((b⁻¹ : w340002) : ℂ) ∈ K := by
          rw [IntermediateField.coe_inv]
          exact inv_mem w791419
        have hR1 : algebraMap w340002 T.R b * algebraMap w340002 T.R b⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ w055743, map_one]
        refine ⟨1, one_mem _, _, w780578 m V _ hinv w067448, right_ne_zero_of_mul_eq_one hR1, ?_⟩
        have h1 : T.ι (algebraMap w340002 T.R b) * T.ι (algebraMap w340002 T.R b⁻¹) = 1 := by
          rw [← map_mul, hR1, map_one]
        rw [map_one, eq_div_iff (right_ne_zero_of_mul_eq_one h1), h1]
    · exact ⟨m.z i, Subring.subset_closure (Or.inr ⟨i, rfl⟩), 1, one_mem _, one_ne_zero,
        by rw [map_one, div_one]⟩
  | one => exact ⟨1, one_mem _, 1, one_mem _, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f1, hf1, g1, hg1, hg10, rfl⟩ := hx
    obtain ⟨f2, hf2, g2, hg2, w377406, rfl⟩ := hy
    refine ⟨f1 * g2 + f2 * g1, add_mem (mul_mem hf1 hg2) (mul_mem hf2 hg1), g1 * g2, mul_mem hg1 hg2,
      mul_ne_zero hg10 w377406, ?_⟩
    have h1 := w713276 g1 hg10
    have h2 := w713276 g2 w377406
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  | neg x _ hx =>
    obtain ⟨f, hf, g, hg, hg0, rfl⟩ := hx
    exact ⟨-f, neg_mem hf, g, hg, hg0, by rw [map_neg, neg_div]⟩
  | inv x _ hx =>
    obtain ⟨f, hf, g, hg, hg0, rfl⟩ := hx
    by_cases w029106 : f = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [w029106]⟩
    · exact ⟨g, hg, f, hf, w029106, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨f1, hf1, g1, hg1, hg10, rfl⟩ := hx
    obtain ⟨f2, hf2, g2, hg2, w377406, rfl⟩ := hy
    exact ⟨f1 * f2, mul_mem hf1 hf2, g1 * g2, mul_mem hg1 hg2, mul_ne_zero hg10 w377406,
      by rw [map_mul, map_mul, div_mul_div_comm]⟩

theorem w414743 {T : w534253} (m : T.w558391) (V : ValuationSubring ℂ) (w811721 : (m.v657442 V ⊤).IsPrime) {S : Set T.R}
    (hS : LinearIndepOn w340002 id S) (w278464 : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.w220534 V ⊤) S)
    {K : IntermediateField ℚ ℂ} (w659806 : ∀ f, f ∈ m.A V K ↔ f ∈ Submodule.span (T.w220534 V K) S)
    {w : ValuationSubring T.Ω} (hw : m.v878938 V w) (y : T.Ω) (hy : y ∈ w925012 T K (Set.range m.z)) (hy0 : y ≠ 0) :
    ∃ c : w340002, c ≠ 0 ∧ (c : ℂ) ∈ K ∧ ∃ f' g' : T.R, ∃ hf' : f' ∈ m.A V ⊤, ∃ hg' : g' ∈ m.A V ⊤,
      (⟨g', hg'⟩ : m.A V ⊤) ∉ m.v657442 V ⊤ ∧ w.valuation (T.ι f') = 1 ∧ w.valuation (T.ι g') = 1 ∧
      y = T.ι (algebraMap w340002 T.R c) * T.ι f' / T.ι g' := by
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have w313712 : ∀ g (hg : g ∈ m.A V ⊤), (⟨g, hg⟩ : m.A V ⊤) ∉ m.v657442 V ⊤ → w.valuation (T.ι g) = 1 := by
    intro g hg w217862
    obtain ⟨h1, h2⟩ := hw ⟨g, hg⟩
    exact le_antisymm ((w.valuation_le_one_iff _).2 h1) (not_lt.1 fun h => w217862 (h2.1 h))
  obtain ⟨f, hf, g, hg, hg0, rfl⟩ := w290783 m V K y hy
  have w029106 : f ≠ 0 := by
    rintro rfl
    simp at hy0
  obtain ⟨cf, w251887, -, w861848, f', -, w210286, rfl, w535001⟩ := w631939 m V w811721 hS w278464 w659806 f hf w029106
  obtain ⟨cg, w234986, -, w212368, g', -, w429964, rfl, w272634⟩ := w631939 m V w811721 hS w278464 w659806 g hg hg0
  refine ⟨cf / cg, div_ne_zero w251887 w234986, by rw [IntermediateField.coe_div]; exact div_mem w861848 w212368,
    f', g', w210286, w429964, w272634, w313712 f' w210286 w535001, w313712 g' w429964 w272634, ?_⟩
  have w568271 : T.ι g' ≠ 0 := fun h => by
    have h2 := w313712 g' w429964 w272634
    rw [h, map_zero] at h2
    exact zero_ne_one h2
  have hcg : T.ι (algebraMap w340002 T.R cg) ≠ 0 := fun h =>
    w234986 ((algebraMap w340002 T.R).injective ((hι (h.trans (map_zero _).symm)).trans (map_zero _).symm))
  have hc : T.ι (algebraMap w340002 T.R cf) = T.ι (algebraMap w340002 T.R (cf / cg)) * T.ι (algebraMap w340002 T.R cg) := by
    rw [← map_mul, ← map_mul, div_mul_cancel₀ _ w234986]
  rw [map_mul, map_mul, hc]
  field_simp

theorem w891827 {T : w534253} (m : T.w558391) (V : ValuationSubring ℂ) (w811721 : (m.v657442 V ⊤).IsPrime) {S : Set T.R}
    (hS : LinearIndepOn w340002 id S) (w278464 : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.w220534 V ⊤) S)
    (K : IntermediateField ℚ ℂ) (w659806 : ∀ f, f ∈ m.A V K ↔ f ∈ Submodule.span (T.w220534 V K) S)
    (π : w340002) (w485110 : π.1 ∈ K) (w452736 : π ≠ 0) (w237831 : V.valuation π.1 < 1)
    (w544724 : ∀ a ∈ K, V.valuation a < 1 → a / π.1 ∈ V)
    (w : ValuationSubring T.Ω) (hw : m.v878938 V w) (w473490 : ∀ y : T.Ω, ∃ j : ℕ, v990159 T π ^ j * y ∈ w) :
    w322545 (w925012 T K (.range m.z)) w (v990159 T π) ∧ ∀ y ∈ w925012 T K (.range m.z), y ∈ w →
            ∃ a b : m.A V ⊤, b ∉ m.v657442 V ⊤ ∧ y * T.ι b.1 = T.ι a.1 := by
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have w482108 : (π : ℂ) ∈ V := (V.valuation_le_one_iff _).1 w237831.le
  have w559861 : ∀ (c : w340002) (f' g' : T.R), w.valuation (T.ι f') = 1 → w.valuation (T.ι g') = 1 →
      w.valuation (T.ι (algebraMap w340002 T.R c) * T.ι f' / T.ι g') = w.valuation (T.ι (algebraMap w340002 T.R c)) := by
    intro c f' g' h1 h2
    rw [map_div₀, map_mul, h1, h2, mul_one, div_one]
  refine ⟨⟨Subfield.subset_closure ⟨algebraMap w340002 T.R π, Or.inl (Subring.mem_map.2 ⟨π, Subring.mem_comap.2
      (Subring.mem_inf.2 ⟨ValuationSubring.mem_top _, w485110⟩), rfl⟩), rfl⟩, ?_, ?_, ?_, w473490⟩, ?_⟩
  · intro h
    apply w452736
    exact (algebraMap w340002 T.R).injective ((hι (h.trans (map_zero _).symm)).trans (map_zero _).symm)
  · exact (w079275 m V w811721 hw π w482108).2.2 w237831
  · intro a ha w350689
    by_cases ha0 : a = 0
    · rw [ha0, map_zero]
      exact zero_le
    obtain ⟨c, hc0, w982931, f', g', hf', hg', -, h1, h2, rfl⟩ := w414743 m V w811721 hS w278464 w659806 hw a ha ha0
    rw [w559861 c f' g' h1 h2] at w350689 ⊢
    have hVc : V.valuation (c : ℂ) < 1 := (w862360 m V w811721 hw c hc0).2.1 w350689
    have hq : ((c / π : w340002) : ℂ) ∈ V := by
      rw [IntermediateField.coe_div]
      exact w544724 _ w982931 hVc
    have hle := (w079275 m V w811721 hw (c / π) hq).1
    have e : T.ι (algebraMap w340002 T.R c) = T.ι (algebraMap w340002 T.R (c / π)) * T.ι (algebraMap w340002 T.R π) := by
      rw [← map_mul, ← map_mul, div_mul_cancel₀ _ w452736]
    rw [e, map_mul]
    calc w.valuation (T.ι (algebraMap w340002 T.R (c / π))) * w.valuation (T.ι (algebraMap w340002 T.R π))
        ≤ 1 * w.valuation (T.ι (algebraMap w340002 T.R π)) := mul_le_mul_of_nonneg_right hle zero_le
      _ = w.valuation (v990159 T π) := one_mul _
  · intro y hy hyw
    by_cases hy0 : y = 0
    · refine ⟨0, 1, fun h => w811721.ne_top ((Ideal.eq_top_iff_one _).2 h), ?_⟩
      rw [hy0, zero_mul]
      simp
    obtain ⟨c, hc0, w982931, f', g', hf', hg', w217862, h1, h2, rfl⟩ := w414743 m V w811721 hS w278464 w659806 hw y hy hy0
    have hw1 : w.valuation (T.ι (algebraMap w340002 T.R c)) ≤ 1 := by
      rw [← w559861 c f' g' h1 h2]
      exact (w.valuation_le_one_iff _).2 hyw
    have w093242 : (c : ℂ) ∈ V := (V.valuation_le_one_iff _).1 ((w862360 m V w811721 hw c hc0).1.1 hw1)
    refine ⟨⟨algebraMap w340002 T.R c * f', mul_mem (w780578 m V c w093242 IntermediateField.mem_top) hf'⟩,
      ⟨g', hg'⟩, w217862, ?_⟩
    have w568271 : T.ι g' ≠ 0 := fun h => by
      rw [h, map_zero] at h2
      exact zero_ne_one h2
    show T.ι (algebraMap w340002 T.R c) * T.ι f' / T.ι g' * T.ι g' = T.ι (algebraMap w340002 T.R c * f')
    rw [div_mul_cancel₀ _ w568271, map_mul]

def w983197 : Prop := ∀ (T : w534253) (m : T.w558391) (V : ValuationSubring ℂ) (p : ℕ), w161820 m V p → ∀ A ∈ T.Op,
  ∀ u ⊆ T.v062926 A, u.Finite → ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧ ∀ K, K₀ ≤ K →
    FiniteDimensional ℚ K → w943908 (w925012 T K (.range m.z)) (w925012 T K (.range m.z ∪ u)) (A.relIndex m.Γ)

def w579223 : Prop := ∀ (T : w534253) (m : T.w558391) (V : ValuationSubring ℂ) (p : ℕ), w161820 m V p →
  ∀ w, m.v878938 V w → ∀ π : w340002, π ≠ 0 → V.valuation (π : ℂ) < 1 → ∀ y : T.Ω, ∃ j : ℕ, v990159 T π ^ j * y ∈ w

theorem w784154 (hD : w983197) (hC : w579223) : w681056 := by
  refine ⟨w735143, ?_⟩
  intro T m V p hG A hA u hu hfin
  obtain ⟨hp, w227138, w534446, s, w099240, w864562⟩ := hG
  obtain ⟨K₁, hK₁, w795580⟩ := hD T m V p ⟨hp, w227138, w534446, s, w099240, w864562⟩ A hA u hu hfin
  obtain ⟨S, hS, w278464⟩ := w864562.w187008
  have w243701 : FiniteDimensional ℚ w227138 := w099240.1
  refine ⟨K₁ ⊔ w227138, inferInstance, fun K hK hKf π w485110 w452736 w237831 w544724 =>
    ⟨w795580 K (le_sup_left.trans hK) hKf, fun w hw => ?_⟩⟩
  exact w891827 m V w864562.w844389 hS (w278464 ⊤ le_top) K (w278464 K (le_sup_right.trans hK)) π w485110 w452736 w237831 w544724 w hw
    (hC T m V p ⟨hp, w227138, w534446, s, w099240, w864562⟩ w hw π w452736 w237831)

section w484627
open Polynomial

theorem w911658 {T : w534253} (m : T.w558391) (f : T.R) : (Set.range (fun g : m.Γ => T.ρ g.1 f)).Finite := by
  obtain ⟨A', hA', hfix⟩ := T.w955998 f
  have hidx : (A'.subgroupOf m.Γ).index ≠ 0 := m.op.2 A' hA'
  have : (A'.subgroupOf m.Γ).FiniteIndex := ⟨hidx⟩
  let φ : m.Γ ⧸ A'.subgroupOf m.Γ → T.R := Quotient.lift (fun g : m.Γ => T.ρ g.1 f) (by
    intro a b hab
    have hmem : ((a⁻¹ * b : m.Γ) : T.G) ∈ A' := Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hab)
    have h1 : T.ρ ((a⁻¹ * b : m.Γ) : T.G) f = f := hfix _ hmem
    show T.ρ a.1 f = T.ρ b.1 f
    have hb : b.1 = a.1 * ((a⁻¹ * b : m.Γ) : T.G) := by simp
    rw [hb, map_mul, AlgEquiv.mul_apply, h1])
  have e : Set.range (fun g : m.Γ => T.ρ g.1 f) = Set.range φ := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, rfl⟩
  rw [e]
  exact Set.finite_range φ

theorem w406819 {T : w534253} (m : T.w558391) (f : T.R) : ∃ P : Polynomial T.R, P.Monic ∧ P.eval f = 0 ∧
    (∀ i, P.coeff i ∈ Algebra.adjoin w340002 (Set.range m.z)) ∧ (f ≠ 0 → P.coeff 0 ≠ 0) := by
  classical
  have hO : ∀ h, h ∈ (w911658 m f).toFinset ↔ ∃ g : m.Γ, T.ρ g.1 f = h := fun h => by
    rw [Set.Finite.mem_toFinset]
    rfl
  refine ⟨∏ h ∈ (w911658 m f).toFinset, (Polynomial.X - Polynomial.C h), monic_prod_of_monic _ _ fun h _ => monic_X_sub_C h,
    ?_, ?_, ?_⟩
  · rw [eval_prod]
    apply Finset.prod_eq_zero ((hO f).2 ⟨1, by simp⟩)
    simp
  · intro i
    refine (m.full _).1 fun g hg => ?_
    have w063764 : (∏ h ∈ (w911658 m f).toFinset, (Polynomial.X - Polynomial.C h)).map (T.ρ g : T.R →+* T.R) =
        ∏ h ∈ (w911658 m f).toFinset, (Polynomial.X - Polynomial.C h) := by
      rw [Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C]
      refine Finset.prod_nbij (fun h => T.ρ g h) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨g', rfl⟩ := (hO a).1 ha
        refine (hO _).2 ⟨⟨g, hg⟩ * g', ?_⟩
        simp [map_mul, AlgEquiv.mul_apply]
      · intro a _ b _ hab
        exact (T.ρ g).injective hab
      · intro a ha
        obtain ⟨g', rfl⟩ := (hO a).1 ha
        refine ⟨T.ρ ((⟨g, hg⟩⁻¹ * g' : m.Γ) : T.G) f, (hO _).2 ⟨_, rfl⟩, ?_⟩
        show T.ρ g (T.ρ ((⟨g, hg⟩⁻¹ * g' : m.Γ) : T.G) f) = T.ρ g'.1 f
        rw [← AlgEquiv.mul_apply, ← map_mul]
        simp
      · intro a _
        rfl
    have h2 := congrArg (fun P => P.coeff i) w063764
    simpa [Polynomial.coeff_map] using h2
  · intro w029106
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun h hh => ?_
    obtain ⟨g', rfl⟩ := (hO h).1 hh
    simp only [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]
    exact fun h0 => w029106 ((T.ρ g'.1).injective (h0.trans (map_zero _).symm))

end w484627

theorem w175760 {p : ℕ} (V : ValuationSubring ℂ) (w573381 : V.valuation (p : ℂ) < 1) (hp : p.Prime) (π r : w340002)
    (w452736 : π ≠ 0) (w237831 : V.valuation (π : ℂ) < 1) : ∃ J : ℕ, ∀ j ≥ J, V.valuation ((π : ℂ) ^ j * r) ≤ 1 := by
  by_cases hr : r = 0
  · exact ⟨0, fun j _ => by simp [hr]⟩
  have w710571 : V.valuation (p : ℂ) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hfin : ∀ x : w340002, FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(x : ℂ)}) := fun x =>
    IntermediateField.adjoin.finiteDimensional (mem_algebraicClosure_iff'.1 x.2)
  have hr0 : (r : ℂ) ≠ 0 := fun h => hr (Subtype.ext h)
  have w877250 : (π : ℂ) ≠ 0 := fun h => w452736 (Subtype.ext h)
  obtain ⟨d, hd⟩ := w426989 V w573381 hp _ (r : ℂ) (IntermediateField.mem_adjoin_simple_self ℚ _) hr0
  obtain ⟨e, he⟩ := w426989 V w573381 hp _ (π : ℂ) (IntermediateField.mem_adjoin_simple_self ℚ _) w877250
  set a := (Module.finrank ℚ (IntermediateField.adjoin ℚ {(r : ℂ)})).factorial with w112074
  set c := (Module.finrank ℚ (IntermediateField.adjoin ℚ {(π : ℂ)})).factorial with w215133
  have ha : 0 < a := Nat.factorial_pos _
  have hc : 0 < c := Nat.factorial_pos _
  have he0 : 0 < e := by
    by_contra h
    push Not at h
    have h1 : 1 ≤ V.valuation (p : ℂ) ^ e := one_le_zpow_of_nonpos₀ (zero_lt_iff.2 w710571) w573381.le h
    have h2 : V.valuation (π : ℂ) ^ c < 1 := pow_lt_one₀ zero_le w237831 hc.ne'
    rw [he] at h2
    exact absurd h1 (not_le.2 h2)
  refine ⟨c * d.natAbs, fun j hj => ?_⟩
  have w456038 : V.valuation (π : ℂ) ^ (j * (a * c)) = V.valuation (p : ℂ) ^ (e * ((j * a : ℕ) : ℤ)) := by
    rw [show j * (a * c) = c * (j * a) by ring, pow_mul, he, zpow_mul, zpow_natCast]
  have w475049 : V.valuation (r : ℂ) ^ (a * c) = V.valuation (p : ℂ) ^ (d * (c : ℤ)) := by
    rw [pow_mul, hd, zpow_mul, zpow_natCast]
  have h1 : (c : ℤ) * |d| ≤ (j : ℤ) := by
    have h := (Nat.cast_le (α := ℤ)).2 hj
    push_cast at h
    exact h
  have w354342 : 0 ≤ e * ((j * a : ℕ) : ℤ) + d * (c : ℤ) := by
    have h2 : -(d * (c : ℤ)) ≤ (c : ℤ) * |d| := by nlinarith [neg_abs_le d, abs_nonneg d]
    have w350689 : (1 : ℤ) ≤ a := by exact_mod_cast ha
    have hj0 : (0 : ℤ) ≤ j := by positivity
    have h4 : (j : ℤ) ≤ j * a := by nlinarith
    have h5 : (j : ℤ) * a ≤ e * (j * a) := le_mul_of_one_le_left (by positivity) (by omega)
    have h3 : (j : ℤ) ≤ e * ((j * a : ℕ) : ℤ) := by push_cast; linarith
    linarith
  have hX : V.valuation ((π : ℂ) ^ j * r) ^ (a * c) ≤ 1 ^ (a * c) := by
    rw [one_pow, map_mul, map_pow, mul_pow, ← pow_mul, w456038, w475049, ← zpow_add₀ w710571]
    exact (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 w710571) w573381.le w354342).trans_eq (zpow_zero _)
  exact (pow_le_pow_iff_left₀ zero_le zero_le (Nat.mul_ne_zero ha.ne' hc.ne')).1 hX

theorem w743798 {Ω : Type} [Field Ω] (w : ValuationSubring Ω) (x : Ω) (n : ℕ) (b : ℕ → Ω)
    (hb : ∀ i < n, b i ∈ w) (h : x ^ n + ∑ i ∈ Finset.range n, b i * x ^ i = 0) : x ∈ w := by
  by_contra hx
  rw [← w.valuation_le_one_iff, not_le] at hx
  have hx0 : w.valuation x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hlt : ∀ i ∈ Finset.range n, w.valuation (b i * x ^ i) < w.valuation x ^ n := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [map_mul, map_pow]
    calc w.valuation (b i) * w.valuation x ^ i ≤ 1 * w.valuation x ^ i :=
          mul_le_mul_of_nonneg_right ((w.valuation_le_one_iff _).2 (hb i hi')) zero_le
      _ = w.valuation x ^ i := one_mul _
      _ < w.valuation x ^ n := pow_lt_pow_right₀ hx hi'
  have hs := Valuation.map_sum_lt w.valuation (pow_ne_zero n hx0) hlt
  have he : ∑ i ∈ Finset.range n, b i * x ^ i = - x ^ n := by linear_combination h
  rw [he, Valuation.map_neg, map_pow] at hs
  exact lt_irrefl _ hs

theorem w861636 {T : w534253} (m : T.w558391) {p : ℕ} (V : ValuationSubring ℂ) (w573381 : V.valuation (p : ℂ) < 1)
    (hp : p.Prime) (π : w340002) (w452736 : π ≠ 0) (w237831 : V.valuation (π : ℂ) < 1) (c : T.R)
    (hc : c ∈ Algebra.adjoin w340002 (Set.range m.z)) :
    ∃ J : ℕ, ∀ j ≥ J, algebraMap w340002 T.R π ^ j * c ∈ m.A V ⊤ := by
  have w793743 : algebraMap w340002 T.R π ∈ m.A V ⊤ :=
    w780578 m V π ((V.valuation_le_one_iff _).1 w237831.le) IntermediateField.mem_top
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨0, fun j _ => mul_mem (pow_mem w793743 j) (Subring.subset_closure (Or.inr ⟨i, rfl⟩))⟩
  | algebraMap r =>
    obtain ⟨J, w513829⟩ := w175760 V w573381 hp π r w452736 w237831
    refine ⟨J, fun j hj => ?_⟩
    rw [← map_pow, ← map_mul]
    refine w780578 m V _ ?_ IntermediateField.mem_top
    rw [← V.valuation_le_one_iff]
    have h := w513829 j hj
    push_cast
    exact h
  | add x y _ _ hx hy =>
    obtain ⟨w585370, h1⟩ := hx
    obtain ⟨w153466, h2⟩ := hy
    exact ⟨max w585370 w153466, fun j hj => by
      rw [mul_add]
      exact add_mem (h1 j (le_of_max_le_left hj)) (h2 j (le_of_max_le_right hj))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨w585370, h1⟩ := hx
    obtain ⟨w153466, h2⟩ := hy
    refine ⟨w585370 + w153466, fun j hj => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = w585370 + k := ⟨j - w585370, by omega⟩
    have e : algebraMap w340002 T.R π ^ (w585370 + k) * (x * y) =
        (algebraMap w340002 T.R π ^ w585370 * x) * (algebraMap w340002 T.R π ^ k * y) := by
      rw [pow_add]
      ring
    rw [e]
    exact mul_mem (h1 w585370 le_rfl) (h2 k (by omega))

theorem w822551 {T : w534253} (m : T.w558391) {p : ℕ} (V : ValuationSubring ℂ) (w573381 : V.valuation (p : ℂ) < 1)
    (hp : p.Prime) (π : w340002) (w452736 : π ≠ 0) (w237831 : V.valuation (π : ℂ) < 1)
    {w : ValuationSubring T.Ω} (hw : m.v878938 V w) (f : T.R) :
    ∃ J : ℕ, T.ι (algebraMap w340002 T.R π ^ J * f) ∈ w := by
  classical
  obtain ⟨P, w022361, hPf, hPc, -⟩ := w406819 m f
  choose J w513829 using fun i => w861636 m V w573381 hp π w452736 w237831 (P.coeff i) (hPc i)
  obtain ⟨t, ht⟩ : ∃ t, t = algebraMap w340002 T.R π ^ ((Finset.range P.natDegree).sup J) := ⟨_, rfl⟩
  refine ⟨(Finset.range P.natDegree).sup J, ?_⟩
  rw [← ht]
  apply w743798 w (T.ι (t * f)) P.natDegree (fun i => T.ι (P.coeff i * t ^ (P.natDegree - i)))
  · intro i hi
    have hle : J i ≤ (Finset.range P.natDegree).sup J * (P.natDegree - i) :=
      le_trans (Finset.le_sup (f := J) (Finset.mem_range.2 hi)) (Nat.le_mul_of_pos_right _ (by omega))
    have hmem := w513829 i _ hle
    have e : P.coeff i * t ^ (P.natDegree - i) =
        algebraMap w340002 T.R π ^ ((Finset.range P.natDegree).sup J * (P.natDegree - i)) * P.coeff i := by
      rw [ht, ← pow_mul, mul_comm]
    show T.ι (P.coeff i * t ^ (P.natDegree - i)) ∈ w
    rw [e]
    exact (hw ⟨_, hmem⟩).1
  · have w000881 : P.eval f = ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * f ^ i := Polynomial.eval_eq_sum_range f
    have key : ∑ i ∈ Finset.range P.natDegree, P.coeff i * t ^ (P.natDegree - i) * (t * f) ^ i + (t * f) ^ P.natDegree =
        t ^ P.natDegree * P.eval f := by
      rw [w000881, Finset.sum_range_succ, w022361.coeff_natDegree, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ P.natDegree := le_of_lt (Finset.mem_range.1 hi)
        have e2 : t ^ P.natDegree = t ^ (P.natDegree - i) * t ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
        rw [e2]
        ring
      · ring
    have h0 : ∑ i ∈ Finset.range P.natDegree, P.coeff i * t ^ (P.natDegree - i) * (t * f) ^ i + (t * f) ^ P.natDegree = 0 := by
      rw [key, hPf, mul_zero]
    have h1 := congrArg T.ι h0
    rw [map_add, map_sum, map_zero] at h1
    rw [add_comm]
    simpa only [map_mul, map_pow] using h1

theorem w690631 {T : w534253} (m : T.w558391) {p : ℕ} (V : ValuationSubring ℂ) (w573381 : V.valuation (p : ℂ) < 1)
    (hp : p.Prime) (π : w340002) (w452736 : π ≠ 0) (w237831 : V.valuation (π : ℂ) < 1)
    {w : ValuationSubring T.Ω} (hw : m.v878938 V w) (w811721 : (m.v657442 V ⊤).IsPrime) {S : Set T.R}
    (hS : LinearIndepOn w340002 id S) (w278464 : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.w220534 V ⊤) S)
    (b : T.R) (hb : b ≠ 0) :
    ∃ J : ℕ, w.valuation (T.ι (algebraMap w340002 T.R π)) ^ J ≤ w.valuation (T.ι b) := by
  obtain ⟨P, w022361, hPb, hPc, hP0⟩ := w406819 m b
  have hc0 := hP0 hb
  have hQ : b * P.divX.eval b = - P.coeff 0 := by
    have h := congrArg (Polynomial.eval b) (Polynomial.X_mul_divX_add P)
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, hPb] at h
    linear_combination h
  obtain ⟨w585370, hJ1⟩ := w822551 m V w573381 hp π w452736 w237831 hw (P.divX.eval b)
  obtain ⟨w153466, hJ2⟩ := w861636 m V w573381 hp π w452736 w237831 _ (hPc 0)
  have hmem := hJ2 w153466 le_rfl
  have w960712 : algebraMap w340002 T.R π ≠ 0 := (map_ne_zero_iff _ (algebraMap w340002 T.R).injective).2 w452736
  have w713276 : algebraMap w340002 T.R π ^ w153466 * P.coeff 0 ≠ 0 := mul_ne_zero (pow_ne_zero _ w960712) hc0
  obtain ⟨d, w579870, w553822, -, g', -, w429964, w375690, w217862⟩ := w631939 m V w811721 hS w278464 w278464 _ hmem w713276
  have w345067 : w.valuation (T.ι g') = 1 := by
    obtain ⟨h1, h2⟩ := hw ⟨g', w429964⟩
    exact le_antisymm ((w.valuation_le_one_iff _).2 h1) (not_lt.1 fun h => w217862 (h2.1 h))
  obtain ⟨w710860, w846345⟩ := w175760 V w573381 hp π d⁻¹ w452736 w237831
  have hq : ((π ^ w710860 * d⁻¹ : w340002) : ℂ) ∈ V := by
    rw [← V.valuation_le_one_iff]
    have h := w846345 w710860 le_rfl
    push_cast
    exact h
  have w689217 := (w079275 m V w811721 hw (π ^ w710860 * d⁻¹) hq).1
  have hx1 : w.valuation (T.ι (algebraMap w340002 T.R π)) ≤ 1 :=
    (w079275 m V w811721 hw π ((V.valuation_le_one_iff _).1 w237831.le)).1
  have hA : w.valuation (T.ι (algebraMap w340002 T.R π)) ^ w710860 ≤ w.valuation (T.ι (algebraMap w340002 T.R d)) := by
    have e : T.ι (algebraMap w340002 T.R π) ^ w710860 = T.ι (algebraMap w340002 T.R (π ^ w710860 * d⁻¹)) * T.ι (algebraMap w340002 T.R d) := by
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ w579870, mul_one]
    rw [← map_pow, e, map_mul]
    calc w.valuation (T.ι (algebraMap w340002 T.R (π ^ w710860 * d⁻¹))) * w.valuation (T.ι (algebraMap w340002 T.R d))
        ≤ 1 * w.valuation (T.ι (algebraMap w340002 T.R d)) := mul_le_mul_of_nonneg_right w689217 zero_le
      _ = _ := one_mul _
  have hB : w.valuation (T.ι (algebraMap w340002 T.R d)) =
      w.valuation (T.ι (algebraMap w340002 T.R π)) ^ w153466 * (w.valuation (T.ι b) * w.valuation (T.ι (P.divX.eval b))) := by
    have e1 := congrArg (fun x => w.valuation (T.ι x)) w375690
    simp only [map_mul, map_pow, w345067, mul_one] at e1
    rw [← e1]
    have e2 : P.coeff 0 = -(b * P.divX.eval b) := by rw [hQ, neg_neg]
    rw [e2, map_neg, Valuation.map_neg, map_mul, map_mul]
  have h1 : w.valuation (T.ι (algebraMap w340002 T.R π)) ^ w585370 * w.valuation (T.ι (P.divX.eval b)) ≤ 1 := by
    have h := (w.valuation_le_one_iff _).2 hJ1
    simp only [map_mul, map_pow] at h
    exact h
  refine ⟨w710860 + w585370, ?_⟩
  calc w.valuation (T.ι (algebraMap w340002 T.R π)) ^ (w710860 + w585370)
      = w.valuation (T.ι (algebraMap w340002 T.R π)) ^ w710860 * w.valuation (T.ι (algebraMap w340002 T.R π)) ^ w585370 := pow_add _ _ _
    _ ≤ (w.valuation (T.ι (algebraMap w340002 T.R π)) ^ w153466 * (w.valuation (T.ι b) * w.valuation (T.ι (P.divX.eval b)))) *
        w.valuation (T.ι (algebraMap w340002 T.R π)) ^ w585370 := mul_le_mul_of_nonneg_right (hB ▸ hA) zero_le
    _ = (w.valuation (T.ι (algebraMap w340002 T.R π)) ^ w153466 * w.valuation (T.ι b)) *
        (w.valuation (T.ι (algebraMap w340002 T.R π)) ^ w585370 * w.valuation (T.ι (P.divX.eval b))) := by ac_rfl
    _ ≤ (w.valuation (T.ι (algebraMap w340002 T.R π)) ^ w153466 * w.valuation (T.ι b)) * 1 :=
        mul_le_mul_of_nonneg_left h1 zero_le
    _ = w.valuation (T.ι (algebraMap w340002 T.R π)) ^ w153466 * w.valuation (T.ι b) := mul_one _
    _ ≤ 1 * w.valuation (T.ι b) := mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le hx1) zero_le
    _ = w.valuation (T.ι b) := one_mul _

theorem w998940 : w579223 := by
  intro T m V p hG w hw π w452736 w237831 y
  obtain ⟨hp, w227138, w534446, s, w099240, w864562⟩ := hG
  obtain ⟨S, hS, w278464⟩ := w864562.w187008
  have w573381 : V.valuation (p : ℂ) < 1 := w864562.w420516.1
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := T.R) y
  have w055743 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have w156631 : T.ι b ≠ 0 := fun h => w055743 (hι (h.trans (map_zero _).symm))
  obtain ⟨w585370, hJ1⟩ := w822551 m V w573381 hp π w452736 w237831 hw a
  obtain ⟨w153466, hJ2⟩ := w690631 m V w573381 hp π w452736 w237831 hw w864562.w844389 hS (w278464 ⊤ le_top) b w055743
  refine ⟨w585370 + w153466, ?_⟩
  rw [← w.valuation_le_one_iff]
  have e : v990159 T π ^ (w585370 + w153466) * (T.ι a / T.ι b) =
      T.ι (algebraMap w340002 T.R π ^ w585370 * a) * (T.ι (algebraMap w340002 T.R π) ^ w153466 / T.ι b) := by
    rw [map_mul, map_pow, pow_add]
    ring
  rw [e, map_mul, map_div₀, map_pow]
  have h1 := (w.valuation_le_one_iff _).2 hJ1
  have h2 : w.valuation (T.ι (algebraMap w340002 T.R π)) ^ w153466 / w.valuation (T.ι b) ≤ 1 :=
    div_le_one_of_le₀ hJ2 zero_le
  calc w.valuation (T.ι (algebraMap w340002 T.R π ^ w585370 * a)) *
        (w.valuation (T.ι (algebraMap w340002 T.R π)) ^ w153466 / w.valuation (T.ι b))
      ≤ 1 * (w.valuation (T.ι (algebraMap w340002 T.R π)) ^ w153466 / w.valuation (T.ι b)) :=
        mul_le_mul_of_nonneg_right h1 zero_le
    _ ≤ 1 := by rw [one_mul]; exact h2

theorem w249510 (hD : w983197) : w681056 := w784154 hD w998940

end w325994

section w523420
open Polynomial

theorem w960157 (T : w534253) {K K' : IntermediateField ℚ ℂ} (h : K ≤ K') (u : Set T.R) :
    w925012 T K u ≤ w925012 T K' u := by
  apply Subfield.closure_mono
  apply Set.image_mono
  apply Set.union_subset_union_left
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨b, ?_, rfl⟩
  simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf] at hb ⊢
  exact ⟨hb.1, h hb.2⟩

theorem w363907 (T : w534253) (u : Set T.R) (y : T.Ω) (hy : y ∈ w925012 T ⊤ u) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ y ∈ w925012 T K u := by
  let ι' := {K : IntermediateField ℚ ℂ // FiniteDimensional ℚ K}
  have hdir : Directed (· ≤ ·) (fun K : ι' => w925012 T K.1 u) := by
    intro K1 K2
    have := K1.2
    have := K2.2
    exact ⟨⟨K1.1 ⊔ K2.1, inferInstance⟩, w960157 T le_sup_left u, w960157 T le_sup_right u⟩
  have hle : w925012 T ⊤ u ≤ ⨆ K : ι', w925012 T K.1 u := by
    apply Subfield.closure_le.2
    rintro _ ⟨c, hc, rfl⟩
    rcases hc with hc | hc
    · obtain ⟨b, -, rfl⟩ := hc
      have hb : IsAlgebraic ℚ (b : ℂ) := mem_algebraicClosure_iff.1 b.2
      have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(b : ℂ)}) :=
        IntermediateField.adjoin.finiteDimensional hb.isIntegral
      refine (le_iSup (fun K : ι' => w925012 T K.1 u) ⟨IntermediateField.adjoin ℚ {(b : ℂ)}, inferInstance⟩)
        (Subfield.subset_closure ⟨algebraMap w340002 T.R b, Or.inl ⟨b, ?_, rfl⟩, rfl⟩)
      simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf]
      exact ⟨ValuationSubring.mem_top _, IntermediateField.mem_adjoin_simple_self ℚ (b : ℂ)⟩
    · exact (le_iSup (fun K : ι' => w925012 T K.1 u) ⟨⊥, inferInstance⟩)
        (Subfield.subset_closure ⟨c, Or.inr hc, rfl⟩)
  have : Nonempty ι' := ⟨⟨⊥, inferInstance⟩⟩
  obtain ⟨K, hK⟩ := (Subfield.mem_iSup_of_directed hdir).1 (hle hy)
  exact ⟨K.1, K.2, hK⟩

theorem w465180 (T : w534253) (u : Set T.R) (Y : Set T.Ω) (hY : Y.Finite) (h : Y ⊆ w925012 T ⊤ u) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ∀ y ∈ Y, y ∈ w925012 T K u := by
  haveI : Finite Y := hY.to_subtype
  choose w881715 hKs hy' using fun y : Y => w363907 T u y.1 (h y.2)
  haveI : ∀ y, FiniteDimensional ℚ (w881715 y) := hKs
  exact ⟨⨆ y, w881715 y, inferInstance, fun y hy => w960157 T (le_iSup w881715 ⟨y, hy⟩) u (hy' ⟨y, hy⟩)⟩

theorem w017259 (T : w534253) (K : IntermediateField ℚ ℂ) (z u : Set T.R) : w925012 T K z ≤ w925012 T K (z ∪ u) :=
  Subfield.closure_mono (Set.image_mono (Set.union_subset_union_right _ Set.subset_union_left))

theorem w860442 {T : w534253} (m : T.w558391) (f : T.R) : (Set.range (fun g : m.Γ => T.ρ g.1 f)).Finite := by
  obtain ⟨A', hA', hfix⟩ := T.w955998 f
  have hidx : (A'.subgroupOf m.Γ).index ≠ 0 := m.op.2 A' hA'
  have : (A'.subgroupOf m.Γ).FiniteIndex := ⟨hidx⟩
  let φ : m.Γ ⧸ A'.subgroupOf m.Γ → T.R := Quotient.lift (fun g : m.Γ => T.ρ g.1 f) (by
    intro a b hab
    have hmem : ((a⁻¹ * b : m.Γ) : T.G) ∈ A' := Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hab)
    have h1 : T.ρ ((a⁻¹ * b : m.Γ) : T.G) f = f := hfix _ hmem
    show T.ρ a.1 f = T.ρ b.1 f
    have hb : b.1 = a.1 * ((a⁻¹ * b : m.Γ) : T.G) := by simp
    rw [hb, map_mul, AlgEquiv.mul_apply, h1])
  have e : Set.range (fun g : m.Γ => T.ρ g.1 f) = Set.range φ := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, rfl⟩
  rw [e]
  exact Set.finite_range φ

theorem w995232 {T : w534253} (m : T.w558391) (A : Subgroup T.G) (hA : A ∈ T.Op) (f : T.R)
    (hf : ∀ g ∈ m.Γ, g ∈ A → T.ρ g f = f) :
    (w860442 m f).toFinset.card ≤ A.relIndex m.Γ := by
  classical
  have hidx : (A.subgroupOf m.Γ).index ≠ 0 := m.op.2 A hA
  have : (A.subgroupOf m.Γ).FiniteIndex := ⟨hidx⟩
  letI := (A.subgroupOf m.Γ).fintypeQuotientOfFiniteIndex
  let φ : m.Γ ⧸ A.subgroupOf m.Γ → T.R := Quotient.lift (fun g : m.Γ => T.ρ g.1 f) (by
    intro a b hab
    have hmem : ((a⁻¹ * b : m.Γ) : T.G) ∈ A := Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hab)
    have h1 : T.ρ ((a⁻¹ * b : m.Γ) : T.G) f = f := hf _ (a⁻¹ * b).2 hmem
    show T.ρ a.1 f = T.ρ b.1 f
    have hb : b.1 = a.1 * ((a⁻¹ * b : m.Γ) : T.G) := by simp
    rw [hb, map_mul, AlgEquiv.mul_apply, h1])
  have e : (w860442 m f).toFinset = Finset.univ.image φ := by
    ext x
    rw [Set.Finite.mem_toFinset, Finset.mem_image]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, Finset.mem_univ _, rfl⟩
    · rintro ⟨q, -, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, rfl⟩
  rw [e]
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
  exact le_rfl

theorem w964893 {T : w534253} (m : T.w558391) (f : T.R) : ∃ P : Polynomial T.R, P.Monic ∧ P.eval f = 0 ∧
    (∀ i, P.coeff i ∈ Algebra.adjoin w340002 (Set.range m.z)) ∧ (f ≠ 0 → P.coeff 0 ≠ 0) ∧
    P.natDegree = (w860442 m f).toFinset.card := by
  classical
  have hO : ∀ h, h ∈ (w860442 m f).toFinset ↔ ∃ g : m.Γ, T.ρ g.1 f = h := fun h => by
    rw [Set.Finite.mem_toFinset]
    rfl
  refine ⟨∏ h ∈ (w860442 m f).toFinset, (Polynomial.X - Polynomial.C h), monic_prod_of_monic _ _ fun h _ => monic_X_sub_C h,
    ?_, ?_, ?_, ?_⟩
  · rw [eval_prod]
    apply Finset.prod_eq_zero ((hO f).2 ⟨1, by simp⟩)
    simp
  · intro i
    refine (m.full _).1 fun g hg => ?_
    have w063764 : (∏ h ∈ (w860442 m f).toFinset, (Polynomial.X - Polynomial.C h)).map (T.ρ g : T.R →+* T.R) =
        ∏ h ∈ (w860442 m f).toFinset, (Polynomial.X - Polynomial.C h) := by
      rw [Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C]
      refine Finset.prod_nbij (fun h => T.ρ g h) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨g', rfl⟩ := (hO a).1 ha
        refine (hO _).2 ⟨⟨g, hg⟩ * g', ?_⟩
        simp [map_mul, AlgEquiv.mul_apply]
      · intro a _ b _ hab
        exact (T.ρ g).injective hab
      · intro a ha
        obtain ⟨g', rfl⟩ := (hO a).1 ha
        refine ⟨T.ρ ((⟨g, hg⟩⁻¹ * g' : m.Γ) : T.G) f, (hO _).2 ⟨_, rfl⟩, ?_⟩
        show T.ρ g (T.ρ ((⟨g, hg⟩⁻¹ * g' : m.Γ) : T.G) f) = T.ρ g'.1 f
        rw [← AlgEquiv.mul_apply, ← map_mul]
        simp
      · intro a _
        rfl
    have h2 := congrArg (fun P => P.coeff i) w063764
    simpa [Polynomial.coeff_map] using h2
  · intro w029106
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun h hh => ?_
    obtain ⟨g', rfl⟩ := (hO h).1 hh
    simp only [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]
    exact fun h0 => w029106 ((T.ρ g'.1).injective (h0.trans (map_zero _).symm))
  · rw [natDegree_prod_of_monic]
    · simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    · intro h _
      exact monic_X_sub_C h

def w422641 {T : w534253} (m : T.w558391) (A : Subgroup T.G) : Subalgebra w340002 T.R where
  carrier := {f | ∀ g ∈ m.Γ, g ∈ A → T.ρ g f = f}
  mul_mem' := by
    intro a b ha hb g hg hgA
    rw [map_mul, ha g hg hgA, hb g hg hgA]
  add_mem' := by
    intro a b ha hb g hg hgA
    rw [map_add, ha g hg hgA, hb g hg hgA]
  algebraMap_mem' := by
    intro c g _ _
    exact AlgEquiv.commutes _ c

theorem w456170 {T : w534253} (m : T.w558391) (A : Subgroup T.G) :
    Algebra.adjoin w340002 (Set.range m.z) ≤ w422641 m A := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩ g hg _
  exact (m.full (m.z i)).2 (Algebra.subset_adjoin ⟨i, rfl⟩) g hg

theorem w309951 {T : w534253} (S : Subalgebra w340002 T.R) (P : Polynomial T.R) (hP : ∀ i, P.coeff i ∈ S)
    (x : T.R) (hx : x ∈ S) : P.eval x ∈ S := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hP i) (pow_mem hx _)

theorem w040602 {T : w534253} (m : T.w558391) (A : Subgroup T.G) (b : T.R) (hb : b ∈ w422641 m A) (w055743 : b ≠ 0) :
    ∃ c ∈ w422641 m A, b * c ∈ Algebra.adjoin w340002 (Set.range m.z) ∧ b * c ≠ 0 := by
  obtain ⟨P, -, hP, hc, h0, -⟩ := w964893 m b
  have h2 := congrArg (eval b) (divX_mul_X_add P)
  rw [eval_add, eval_mul, eval_X, eval_C, hP] at h2
  have h3 : b * -(P.divX.eval b) = P.coeff 0 := by linear_combination -h2
  refine ⟨-(P.divX.eval b), neg_mem (w309951 _ _ ?_ b hb), ?_, ?_⟩
  · intro i
    rw [coeff_divX]
    exact w456170 m A (hc _)
  · rw [h3]; exact hc 0
  · rw [h3]; exact h0 w055743

theorem w303405 {T : w534253} (m : T.w558391) (x : T.R) (hx : x ∈ Algebra.adjoin w340002 (Set.range m.z)) :
    T.ι x ∈ w925012 T ⊤ (Set.range m.z) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Subfield.subset_closure ⟨x, Or.inr hx, rfl⟩
  | algebraMap r =>
    refine Subfield.subset_closure ⟨algebraMap w340002 T.R r, Or.inl ⟨r, ?_, rfl⟩, rfl⟩
    simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf]
    exact ⟨ValuationSubring.mem_top _, IntermediateField.mem_top (F := ℚ) (E := ℂ)⟩
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem w031764 {T : w534253} (m : T.w558391) (A : Subgroup T.G) (hA : A ∈ T.Op) (u : Set T.R) (hu : u ⊆ T.v062926 A)
    (θ : T.Ω) (hθ : θ ∈ w925012 T ⊤ (Set.range m.z ∪ u)) :
    ∃ p : Polynomial T.Ω, p.Monic ∧ p.natDegree ≤ A.relIndex m.Γ ∧ p.eval θ = 0 ∧
      ∀ i, p.coeff i ∈ w925012 T ⊤ (Set.range m.z) := by
  have hN : 1 ≤ A.relIndex m.Γ := Nat.one_le_iff_ne_zero.2 (m.op.2 A hA)
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have hX : (T.w220534 ⊤ ⊤ : Set T.R) ∪ (Set.range m.z ∪ u) ⊆ w422641 m A := by
    rintro x (hx | hx | hx)
    · obtain ⟨r, -, rfl⟩ := Subring.mem_map.1 (SetLike.mem_coe.1 hx)
      exact Subalgebra.algebraMap_mem _ r
    · exact w456170 m A (Algebra.subset_adjoin hx)
    · intro g _ hgA
      exact hu hx g hgA
  have w005232 : Subring.closure (T.ι '' ((T.w220534 ⊤ ⊤ : Set T.R) ∪ (Set.range m.z ∪ u))) ≤
      (w422641 m A).toSubring.map T.ι := by
    refine Subring.closure_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Subring.mem_map.2 ⟨x, hX hx, rfl⟩
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hθ
  obtain ⟨a, ha, rfl⟩ := Subring.mem_map.1 (w005232 hy)
  obtain ⟨b, hb, rfl⟩ := Subring.mem_map.1 (w005232 hw)
  by_cases w055743 : b = 0
  · subst w055743
    refine ⟨X, monic_X, by rw [natDegree_X]; exact hN, by simp, fun i => ?_⟩
    rw [coeff_X]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  obtain ⟨c, hc, hn, w143865⟩ := w040602 m A b hb w055743
  have hc0 : c ≠ 0 := fun h => w143865 (by rw [h, mul_zero])
  have hfx : a * c ∈ w422641 m A := mul_mem ha hc
  obtain ⟨P, w022361, hP, hPc, -, w513159⟩ := w964893 m (a * c)
  have hcard := w995232 m A hA (a * c) hfx
  have w988811 : T.ι (b * c) ≠ 0 := fun h => w143865 (hι (h.trans (map_zero _).symm))
  have w839050 : T.ι c ≠ 0 := fun h => hc0 (hι (h.trans (map_zero _).symm))
  have w191147 : T.ι a / T.ι b = (T.ι (b * c))⁻¹ * T.ι (a * c) := by
    rw [inv_mul_eq_div, map_mul, map_mul, mul_div_mul_right _ _ w839050]
  refine ⟨scaleRoots (P.map T.ι) (T.ι (b * c))⁻¹, (monic_scaleRoots_iff _).2 (w022361.map _), ?_, ?_, ?_⟩
  · rw [natDegree_scaleRoots, natDegree_map_eq_of_injective hι, w513159]
    exact hcard
  · rw [w191147]
    have h := scaleRoots_eval₂_mul (RingHom.id T.Ω) (T.ι (a * c)) (T.ι (b * c))⁻¹ (p := P.map T.ι)
    have h' : eval ((T.ι (b * c))⁻¹ * T.ι (a * c)) (scaleRoots (P.map T.ι) (T.ι (b * c))⁻¹) =
        (T.ι (b * c))⁻¹ ^ (P.map T.ι).natDegree * eval (T.ι (a * c)) (P.map T.ι) := h
    rw [h', eval_map, eval₂_hom, hP, map_zero, mul_zero]
  · intro i
    rw [coeff_scaleRoots, coeff_map]
    exact mul_mem (w303405 m _ (hPc i)) (pow_mem (inv_mem (w303405 m _ hn)) _)

theorem w561116 {T : w534253} (m : T.w558391) (A : Subgroup T.G) (hA : A ∈ T.Op) (u : Set T.R) (hu : u ⊆ T.v062926 A)
    (θ : T.Ω) (hθ : θ ∈ w925012 T ⊤ (Set.range m.z ∪ u)) :
    IsIntegral (w925012 T ⊤ (Set.range m.z)) θ ∧ (minpoly (w925012 T ⊤ (Set.range m.z)) θ).natDegree ≤ A.relIndex m.Γ := by
  obtain ⟨p, w527694, hpd, hp0, hpc⟩ := w031764 m A hA u hu θ hθ
  have hl : p ∈ Polynomial.lifts (algebraMap (w925012 T ⊤ (Set.range m.z)) T.Ω) :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hpc n⟩, rfl⟩
  obtain ⟨q, hqp, w146431, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl w527694
  have w190203 : Polynomial.aeval θ q = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hqp, hp0]
  refine ⟨⟨q, hqm, by rw [← Polynomial.aeval_def]; exact w190203⟩, ?_⟩
  refine le_trans (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hqm.ne_zero w190203)) ?_
  rw [w146431]
  exact hpd


theorem w395993 {T : w534253} (m : T.w558391) (A : Subgroup T.G) (hA : A ∈ T.Op) (u : Set T.R) (hu : u ⊆ T.v062926 A)
    (hfin : u.Finite) : ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧ ∀ K, K₀ ≤ K →
    FiniteDimensional ℚ K → w943908 (w925012 T K (.range m.z)) (w925012 T K (.range m.z ∪ u)) (A.relIndex m.Γ) := by
  classical
  haveI : CharZero T.Ω := charZero_of_injective_ringHom
    (f := ((algebraMap T.R T.Ω).comp (algebraMap w340002 T.R)).comp (algebraMap ℚ w340002)) (RingHom.injective _)
  set F := w925012 T ⊤ (Set.range m.z) with hF
  haveI : CharZero F := charZero_of_inj_zero fun n h => by
    have h' := congrArg F.subtype h
    rw [map_natCast, map_zero] at h'
    exact Nat.cast_eq_zero.1 h'
  have hmem : ∀ x ∈ u, T.ι x ∈ w925012 T ⊤ (Set.range m.z ∪ u) := fun x hx =>
    Subfield.subset_closure ⟨x, Or.inr (Or.inr hx), rfl⟩
  let E : IntermediateField F T.Ω := IntermediateField.adjoin F (T.ι '' u)
  haveI : Finite (T.ι '' u) := (hfin.image _).to_subtype
  have hint : ∀ x ∈ T.ι '' u, IsIntegral F x := by
    rintro _ ⟨x, hx, rfl⟩
    exact (w561116 m A hA u hu _ (hmem x hx)).1
  haveI : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin hint
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F E
  have w026671 : IntermediateField.adjoin F {(α : T.Ω)} = E := by
    simpa only [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] using
      congrArg IntermediateField.lift hα
  have w204204 : ∀ x : F, algebraMap F T.Ω x ∈ w925012 T ⊤ (Set.range m.z ∪ u) := fun x =>
    w017259 T ⊤ _ u x.2
  have w974015 : E ≤ (w925012 T ⊤ (Set.range m.z ∪ u)).toIntermediateField w204204 := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmem x hx
  have w150875 : (α : T.Ω) ∈ w925012 T ⊤ (Set.range m.z ∪ u) := w974015 α.2
  obtain ⟨w229893, w970509⟩ := w561116 m A hA u hu _ w150875
  have hq : ∀ x ∈ u, ∃ q : Polynomial F, Polynomial.aeval (α : T.Ω) q = T.ι x := by
    intro x hx
    have h1 : T.ι x ∈ IntermediateField.adjoin F {(α : T.Ω)} := by
      rw [w026671]
      exact IntermediateField.subset_adjoin F _ ⟨x, hx, rfl⟩
    have h2 : T.ι x ∈ (IntermediateField.adjoin F {(α : T.Ω)}).toSubalgebra := h1
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic w229893.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at h2
    obtain ⟨q, hq⟩ := (AlgHom.mem_range _).1 h2
    exact ⟨q, hq⟩
  choose! q hq using hq
  set μ := minpoly F (α : T.Ω) with hμ
  let Y : Set T.Ω := Set.range (fun i : Fin (μ.natDegree + 1) => ((μ.coeff i : F) : T.Ω)) ∪
    ⋃ x ∈ u, Set.range (fun i : Fin ((q x).natDegree + 1) => (((q x).coeff i : F) : T.Ω))
  have w179044 : Y.Finite := (Set.finite_range _).union (hfin.biUnion fun x _ => Set.finite_range _)
  have w929447 : Y ⊆ w925012 T ⊤ (Set.range m.z) := by
    rintro y (⟨i, rfl⟩ | hy)
    · exact (μ.coeff i).2
    · obtain ⟨x, -, i, rfl⟩ := Set.mem_iUnion₂.1 hy
      exact ((q x).coeff i).2
  obtain ⟨K₀, w693292, hK₀⟩ := w465180 T _ Y w179044 w929447
  refine ⟨K₀, w693292, fun K hK _ => ?_⟩
  set w821864 := w925012 T K (Set.range m.z) with w612022
  have w245841 : ∀ y ∈ Y, y ∈ w821864 := fun y hy => w960157 T hK _ (hK₀ y hy)
  have w609320 : ∀ n, ((μ.coeff n : F) : T.Ω) ∈ w821864 := by
    intro n
    by_cases hn : n ≤ μ.natDegree
    · exact w245841 _ (Or.inl ⟨⟨n, Nat.lt_succ_of_le hn⟩, rfl⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hn)]
      exact zero_mem _
  have w715305 : ∀ x ∈ u, ∀ n, (((q x).coeff n : F) : T.Ω) ∈ w821864 := by
    intro x hx n
    by_cases hn : n ≤ (q x).natDegree
    · exact w245841 _ (Or.inr (Set.mem_iUnion₂.2 ⟨x, hx, ⟨n, Nat.lt_succ_of_le hn⟩, rfl⟩))
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hn)]
      exact zero_mem _
  have hl : μ.map (algebraMap F T.Ω) ∈ Polynomial.lifts (algebraMap w821864 T.Ω) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, w609320 n⟩, by rw [coeff_map]; rfl⟩
  obtain ⟨w584401, w553263, w953832, w269456⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((minpoly.monic w229893).map _)
  have w570989 : Polynomial.aeval (α : T.Ω) w584401 = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, w553263, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval F (α : T.Ω)
  have w031867 : IsIntegral w821864 (α : T.Ω) := ⟨w584401, w269456, by rw [← Polynomial.aeval_def]; exact w570989⟩
  have hdk : w584401.natDegree = μ.natDegree := by
    rw [w953832, natDegree_map]
  have w372449 : 0 < μ.natDegree := minpoly.natDegree_pos w229893
  have hsub : w925012 T K (Set.range m.z ∪ u) ≤ (IntermediateField.adjoin w821864 {(α : T.Ω)}).toSubfield := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hx | hx | hx
    · exact IntermediateField.algebraMap_mem _ (⟨T.ι x, Subfield.subset_closure ⟨x, Or.inl hx, rfl⟩⟩ : w821864)
    · exact IntermediateField.algebraMap_mem _ (⟨T.ι x, Subfield.subset_closure ⟨x, Or.inr hx, rfl⟩⟩ : w821864)
    · show T.ι x ∈ IntermediateField.adjoin w821864 {(α : T.Ω)}
      rw [← hq x hx, Polynomial.aeval_eq_sum_range]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def]
      refine mul_mem ?_ (pow_mem (IntermediateField.mem_adjoin_simple_self w821864 _) _)
      exact IntermediateField.algebraMap_mem _ (⟨_, w715305 x hx i⟩ : w821864)
  refine ⟨w017259 T K _ u, fun i : Fin (A.relIndex m.Γ) => (α : T.Ω) ^ (i : ℕ), fun y hy => ?_⟩
  have h2 : y ∈ (IntermediateField.adjoin w821864 {(α : T.Ω)}).toSubalgebra := hsub hy
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic w031867.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at h2
  obtain ⟨r, rfl⟩ := (AlgHom.mem_range _).1 h2
  have w713276 : w584401 ≠ 1 := fun h => by
    have := congrArg natDegree h
    rw [natDegree_one, hdk] at this
    omega
  have hlt := natDegree_modByMonic_lt r w269456 w713276
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root w570989, Polynomial.aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, ?_⟩, rfl⟩)
  rw [Finset.mem_range] at hi
  omega

end w523420

theorem w782139 : w681056 :=
  w249510 fun _ m _ _ _ A hA u hu hfin => w395993 m A hA u hu hfin

end w581521.v169275
