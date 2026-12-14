import P.M68678

noncomputable section
namespace w439130.w057554
open w439130.w469703 Classical
namespace w526362

theorem w329982 (p : ℕ) [Fact p.Prime] (M : ℝ) (hM : M < 1) :
    ∃ x : PadicAlgCl p, x ≠ 0 ∧ M < ‖x‖ ∧ ‖x‖ < 1 := by
  obtain ⟨t, w846707, w038255⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have hM' : max M 0 < 1 := max_lt hM one_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one w846707 hM'
  have w143865 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [pow_zero] at hn
      linarith
    · exact h
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq t w143865
  have w286368 : ‖y‖ ^ n = ‖t‖ := by rw [← norm_pow, hy]
  have h1 : max M 0 < ‖y‖ := lt_of_pow_lt_pow_left₀ n (norm_nonneg y) (w286368 ▸ hn)
  have h2 : ‖y‖ < 1 := by
    by_contra h
    have := one_le_pow₀ (n := n) (not_lt.mp h)
    linarith
  exact ⟨y, norm_pos_iff.mp (lt_of_le_of_lt (le_max_right _ _) h1),
    lt_of_le_of_lt (le_max_left _ _) h1, h2⟩

theorem w580720 (p : ℕ) [Fact p.Prime] (M : ℝ) (hM : M < 1) :
    ∃ x y : PadicAlgCl p, x ≠ 0 ∧ y ≠ 0 ∧ M < ‖x‖ ∧ ‖x‖ < ‖y‖ ∧ ‖y‖ < 1 := by
  obtain ⟨x, hx, w006910, hx1⟩ := w329982 p M hM
  obtain ⟨y, hy, hxy, hy1⟩ := w329982 p ‖x‖ hx1
  exact ⟨x, y, hx, hy, w006910, hxy, hy1⟩

theorem w681490 {p : ℕ} [Fact p.Prime] {c x : PadicAlgCl p} (hx : x ≠ 0)
    (hcx : ‖c‖ < ‖x‖) (hx1 : ‖x‖ < 1) : w668408 c 0 x :=
  ⟨Or.inr rfl, hx, hx1, by rw [norm_zero, max_eq_right (norm_nonneg _)]; exact hcx⟩

theorem w712862 {p : ℕ} [Fact p.Prime] {c x : PadicAlgCl p} (hc : c ≠ 0) (hx : x ≠ 0)
    (hcx : ‖c‖ < ‖x‖) (hx1 : ‖x‖ < 1) : w668408 c 0 (c / x) := by
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
  refine ⟨Or.inr rfl, div_ne_zero hc hx, ?_, ?_⟩
  · rw [norm_div, div_lt_one hxp]
    exact hcx
  · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ hxp]
    exact mul_lt_of_lt_one_right hcp hx1

theorem w898118 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (w553964 γ, -w875373 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem w997726 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    γ ≤ δ ↔ w553964 γ < w553964 δ ∨ (w553964 γ = w553964 δ ∧ w875373 δ ≤ w875373 γ) := by
  rw [w898118 γ hγ, w898118 δ hδ, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  simp only [neg_le_neg_iff]
  rw [← w898118 γ hγ, ← w898118 δ hδ]

theorem w901166 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : w289150 l D z c) (ρ : PadicAlgCl p) (h : w668408 c 0 ρ) :
    H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  have h1 := H.w290733 0 ρ h Polynomial.X
  simp only [Polynomial.aeval_X, map_zero, sub_zero, Polynomial.support_X,
    Finset.sup_singleton, Polynomial.coeff_X_one, map_one, map_div₀] at h1
  have w713276 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr h.2.1
  exact (div_eq_one_iff_eq w713276).mp h1

theorem w059168 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : w289150 l D z c) (hs : H.w783729) :
    ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∀ ρ, w668408 c 0 ρ →
      H.v 0 ρ (D z) = H.v 0 ρ (algebraMap (PadicAlgCl p) F (κ * ρ ^ (if c = 0 then 0 else 1))) := by
  obtain ⟨κ, hκ, hst⟩ := hs
  refine ⟨κ, hκ, fun ρ hρ => ?_⟩
  have h1 := hst 0 ρ hρ
  set q := algebraMap (PadicAlgCl p) F κ * (if c = 0 then 1 else z) with hq
  have w008990 : H.v 0 ρ q =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (κ * ρ ^ (if c = 0 then 0 else 1))) := by
    rw [hq, map_mul (algebraMap (PadicAlgCl p) F), (H.v 0 ρ).map_mul, (H.v 0 ρ).map_mul]
    congr 1
    split_ifs
    · simp
    · rw [pow_one, w901166 H ρ hρ]
  have h2 : H.v 0 ρ (D z / q) = 1 := by
    have := Valuation.map_add_eq_of_lt_right (H.v 0 ρ) (x := D z / q - 1) (y := 1)
      (by rwa [map_one])
    rwa [sub_add_cancel, map_one] at this
  have w190203 : H.v 0 ρ q ≠ 0 := by
    rw [w008990, Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr
      (mul_ne_zero hκ (pow_ne_zero _ hρ.2.1))
  rw [map_div₀, div_eq_one_iff_eq w190203] at h2
  rw [h2, w008990]

theorem w214081 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : w289150 l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (g : F) (κ : PadicAlgCl p) (hκ : κ ≠ 0) (k : ℕ)
    (hg : ∀ ρ, w668408 c 0 ρ → H.v 0 ρ g = H.v 0 ρ (algebraMap (PadicAlgCl p) F (κ * ρ ^ k))) :
    w875373 (w g) = if b then (k : ℤ) else -(k : ℤ) := by
  obtain ⟨hb, w732136⟩ := hw
  have hlg : ∀ ρ, w668408 c 0 ρ → w553964 (H.v 0 ρ g) = Real.log ‖κ‖ + k * Real.log ‖ρ‖ := by
    intro ρ hρ
    rw [hg ρ hρ, H.norm, norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.mpr hκ)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hρ.2.1)), Real.log_pow]
  obtain ⟨x0, hx0, w027884, w721737⟩ := w329982 p ‖c‖ H.thin
  have hg0 : g ≠ 0 := by
    rintro rfl
    have := hg x0 (w681490 hx0 w027884 w721737)
    rw [map_zero, eq_comm, Valuation.zero_iff] at this
    exact (mul_ne_zero hκ (pow_ne_zero _ hx0))
      ((map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mp this)
  obtain ⟨r, hr1, hr⟩ := w732136 g hg0
  obtain ⟨x, y, hx, hy, w006910, hxy, hy1⟩ := w580720 p (max r ‖c‖) (max_lt hr1 H.thin)
  have key : ∀ x : PadicAlgCl p, x ≠ 0 → max r ‖c‖ < ‖x‖ → ‖x‖ < 1 →
      w553964 (w g) + (w875373 (w g) : ℝ) * Real.log ‖x‖ =
        Real.log ‖κ‖ + (if b then 0 else k * Real.log ‖c‖) +
          (((if b then (k : ℤ) else -(k : ℤ)) : ℤ) : ℝ) * Real.log ‖x‖ := by
    intro x hx h1 h2
    have hcx : ‖c‖ < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) h1
    have hrx : r < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) h1
    cases b
    · have hc := hb rfl
      have hadm := w712862 hc hx hcx h2
      have e := hr (c / x) hadm
        (by simp only [Bool.false_eq_true, ite_false, div_div_cancel₀ hc]; exact hrx)
      simp only [Bool.false_eq_true, ite_false, div_div_cancel₀ hc] at e ⊢
      rw [← e, hlg _ hadm, norm_div,
        Real.log_div (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hx)]
      push_cast
      ring
    · have hadm := w681490 hx hcx h2
      have e := hr x hadm (by simp only [ite_true]; exact hrx)
      simp only [ite_true] at e ⊢
      rw [← e, hlg _ hadm]
      simp
  have e1 := key x hx w006910 (hxy.trans hy1)
  have e2 := key y hy (w006910.trans hxy) hy1
  have w463900 : Real.log ‖x‖ < Real.log ‖y‖ := Real.log_lt_log (norm_pos_iff.mpr hx) hxy
  have h3 : ((w875373 (w g) : ℝ) - (((if b then (k : ℤ) else -(k : ℤ)) : ℤ) : ℝ)) *
      (Real.log ‖x‖ - Real.log ‖y‖) = 0 := by linear_combination e1 - e2
  rcases mul_eq_zero.mp h3 with h | h
  · exact_mod_cast sub_eq_zero.mp h
  · exact absurd (sub_eq_zero.mp h) w463900.ne

theorem w889071 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : w289150 l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (g h : F) (hle : ∀ ρ, w668408 c 0 ρ → H.v 0 ρ g ≤ H.v 0 ρ h) : w g ≤ w h := by
  obtain ⟨hb, w732136⟩ := hw
  obtain ⟨x0, hx0, w027884, w721737⟩ := w329982 p ‖c‖ H.thin
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_le
  by_cases hh : h = 0
  · exfalso
    have := hle x0 (w681490 hx0 w027884 w721737)
    rw [hh, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hg this
  obtain ⟨w510753, w737166, w840286⟩ := w732136 g hg
  obtain ⟨w156232, w216287, w062830⟩ := w732136 h hh
  have hM1 : max (max w510753 w156232) ‖c‖ < 1 := max_lt (max_lt w737166 w216287) H.thin
  have key : ∀ x : PadicAlgCl p, x ≠ 0 → max (max w510753 w156232) ‖c‖ < ‖x‖ → ‖x‖ < 1 →
      w553964 (w g) + (w875373 (w g) : ℝ) * Real.log ‖x‖ ≤ w553964 (w h) + (w875373 (w h) : ℝ) * Real.log ‖x‖ := by
    intro x hx h1 h2
    have hcx : ‖c‖ < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) h1
    have hgx : w510753 < ‖x‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h1
    have hhx : w156232 < ‖x‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h1
    obtain ⟨ρ, hρ, w992962⟩ : ∃ ρ, w668408 c 0 ρ ∧ (if b then ρ else c / ρ) = x := by
      cases b
      · refine ⟨c / x, w712862 (hb rfl) hx hcx h2, ?_⟩
        simp only [Bool.false_eq_true, ite_false]
        exact div_div_cancel₀ (hb rfl)
      · exact ⟨x, w681490 hx hcx h2, by simp⟩
    have eg := w840286 ρ hρ (by rw [w992962]; exact hgx)
    have w766643 := w062830 ρ hρ (by rw [w992962]; exact hhx)
    rw [w992962] at eg w766643
    rw [← eg, ← w766643]
    have w173606 : H.v 0 ρ g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have w735866 : H.v 0 ρ h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
    rcases (w997726 _ _ w173606 w735866).mp (hle ρ hρ) with h3 | ⟨h3, _⟩
    · exact h3.le
    · exact h3.le
  have w316762 : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have w291673 : w h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rw [w997726 _ _ w316762 w291673]
  rcases lt_trichotomy (w553964 (w g)) (w553964 (w h)) with h3 | h3 | h3
  · exact Or.inl h3
  · refine Or.inr ⟨h3, ?_⟩
    by_contra h4
    obtain ⟨x, hx, w006910, hx1⟩ := w329982 p _ hM1
    have hs : Real.log ‖x‖ < 0 := Real.log_neg (norm_pos_iff.mpr hx) hx1
    have h5 := key x hx w006910 hx1
    have w911673 : (0 : ℝ) < (w875373 (w h) : ℝ) - w875373 (w g) := by
      have : w875373 (w g) < w875373 (w h) := not_le.mp h4
      exact sub_pos.mpr (by exact_mod_cast this)
    have h7 := mul_neg_of_pos_of_neg w911673 hs
    rw [sub_mul] at h7
    linarith
  · exfalso
    set d := w553964 (w g) - w553964 (w h) with hd
    set e := |(w875373 (w h) : ℝ) - w875373 (w g)| with he
    have w579870 : 0 < d := sub_pos.mpr h3
    have he0 : 0 ≤ e := abs_nonneg _
    have w190203 : 0 < d / (e + 1) := div_pos w579870 (by linarith)
    have w354342 : Real.exp (-(d / (e + 1))) < 1 := 
      (Real.exp_lt_exp.mpr (show -(d / (e + 1)) < 0 by linarith)).trans_eq Real.exp_zero
    obtain ⟨x, hx, w006910, hx1⟩ := w329982 p _ (max_lt hM1 w354342)
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hs : Real.log ‖x‖ < 0 := Real.log_neg hxp hx1
    have hs1 : -(d / (e + 1)) < Real.log ‖x‖ :=
      (Real.lt_log_iff_exp_lt hxp).mpr (lt_of_le_of_lt (le_max_right _ _) w006910)
    have h5 := key x hx (lt_of_le_of_lt (le_max_left _ _) w006910) hx1
    have w911673 : d ≤ ((w875373 (w h) : ℝ) - w875373 (w g)) * Real.log ‖x‖ := by
      rw [hd, sub_mul]
      linarith
    have h7 : ((w875373 (w h) : ℝ) - w875373 (w g)) * Real.log ‖x‖ ≤ e * -Real.log ‖x‖ := by
      rw [he, ← abs_of_neg hs, ← abs_mul]
      exact le_abs_self _
    have w376869 : e * -Real.log ‖x‖ ≤ e * (d / (e + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) he0
    have w004267 : e * (d / (e + 1)) < d := by
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith

theorem w961556 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : v420879 l D)
    (i : A.I) (b : Bool) (w : Valuation F Γ) (hw : (A.H i).Germ b w) :
    A.v977017 (i, 0) w ∧ A.drop (i, 0) w ≤ if A.c i = 0 then 1 else 0 := by
  have hz := w214081 (A.H i) b w hw (A.z i) 1 one_ne_zero 1
    (fun ρ hρ => by rw [w901166 _ ρ hρ, one_mul, pow_one])
  obtain ⟨κ, hκ, w322788⟩ := w059168 (A.H i) (A.w748480 i)
  have hDz := w214081 (A.H i) b w hw (D (A.z i)) κ hκ _ w322788
  refine ⟨⟨Or.inr rfl, ?_, fun g h hle => w889071 (A.H i) b w hw g h hle⟩, ?_⟩
  · simp only [map_zero, sub_zero]
    rw [hz]
    cases b
    · simp
    · simp
  · unfold v420879.drop
    simp only [map_zero, sub_zero]
    rw [hz, hDz]
    by_cases hc : A.c i = 0
    · cases b
      · exact absurd hc (hw.1 rfl)
      · simp [hc]
    · cases b <;> simp [hc]

theorem w385478 (x : Γ) (hx : x ≠ 0) :
    x = ((Multiplicative.ofAdd (toLex (w553964 x, -w875373 x)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  unfold w553964 w875373
  rw [dif_neg hx, dif_neg hx, neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero hx]
  rfl

theorem w760292 (r : ℝ) (n : ℤ) :
    w553964 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold w553964
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem w124209 (r : ℝ) (n : ℤ) :
    w875373 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold w875373
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem w976604 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (x * y) = w553964 x + w553964 y ∧ w875373 (x * y) = w875373 x + w875373 y := by
  rw [w385478 x hx, w385478 y hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, w760292, w124209]
  exact ⟨trivial, by ring⟩

theorem w249090 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ w553964 x < w553964 y ∨ (w553964 x = w553964 y ∧ w875373 y ≤ w875373 x) := by
  rw [w385478 x hx, w385478 y hy, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  simp only [w760292, w124209, neg_le_neg_iff]

theorem w659114 : w553964 1 = 0 ∧ w875373 1 = 0 := by
  have h : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h, w760292, w124209]
  simp

theorem w038007 : w553964 0 = 0 ∧ w875373 0 = 0 := by
  unfold w553964 w875373
  simp

theorem w692134 {x : Γ} (hx : x ≠ 0) (h0 : w553964 x = 0) : x ≤ 1 ↔ 0 ≤ w875373 x := by
  rw [w249090 hx one_ne_zero, w659114.1, w659114.2, h0]
  simp

theorem w368658 {x : Γ} (hx : x ≠ 0) (h0 : w553964 x = 0) (h1 : w875373 x = 0) : x = 1 := by
  rw [w385478 x hx, h0, h1, neg_zero]
  rfl

theorem w247169 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : w877358 K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  refine w368658 ?_ (hu.1 _) (hu.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact hc

theorem w635510 {F : Type} [Field F] (v : Valuation F Γ) {x : F} (h : v (x - 1) < 1) :
    v x = 1 := by
  have e : x = (x - 1) + 1 := by ring
  rw [e, Valuation.map_add_eq_of_lt_right v (by rw [map_one]; exact h), map_one]

theorem w052741 {F : Type} [Field F] (v : Valuation F Γ) (s : Multiset F)
    (hs : ∀ x ∈ s, v x ≠ 0) :
    v s.prod ≠ 0 ∧ w553964 (v s.prod) = (s.map fun x => w553964 (v x)).sum ∧
      w875373 (v s.prod) = (s.map fun x => w875373 (v x)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [w659114]
  | cons a s ih =>
    obtain ⟨h0, h1, h2⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    have ha := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.prod_cons, map_mul, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.sum_cons, (w976604 ha h0).1, (w976604 ha h0).2, h1, h2]
    exact ⟨mul_ne_zero ha h0, rfl, rfl⟩

theorem w221849 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (z : F)
    (P : Polynomial K) : Polynomial.aeval z P =
      algebraMap K F P.leadingCoeff * (P.roots.map fun α => z - algebraMap K F α).prod := by
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun α _ => ?_
  simp

theorem w301076 {K : Type} [DecidableEq K] (s : Multiset K) (a : K) :
    (s.map fun α => if α = a then (1 : ℤ) else 0).sum = s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : b = a
    · subst h; simp; ring
    · simp [h, Ne.symm h]

theorem w585787 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : v930451 D z c) {a : PadicAlgCl p} (ha : w231743 c a) (b : PadicAlgCl p) :
    H.u a (z - algebraMap (PadicAlgCl p) F b) ≠ 0 ∧
      w875373 (H.u a (z - algebraMap (PadicAlgCl p) F b)) = if b = a then 1 else 0 := by
  obtain ⟨w618899, h1⟩ := H.place a ha
  have w713276 : H.u a (z - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
    intro h0
    rw [h0, w038007.2] at h1
    exact absurd h1 (by norm_num)
  by_cases hb : b = a
  · subst hb
    simp [w713276, h1]
  · have hlt : H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
      refine lt_of_le_of_ne ((w692134 w713276 (w618899.1 _)).2 (by rw [h1]; norm_num)) ?_
      intro h
      rw [h, w659114.2] at h1
      exact absurd h1 (by norm_num)
    have hc : H.u a (algebraMap (PadicAlgCl p) F (a - b)) = 1 :=
      w247169 w618899 (sub_ne_zero.2 (Ne.symm hb))
    have e : z - algebraMap (PadicAlgCl p) F b =
        (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F (a - b) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact hlt), hc, if_neg hb]
    exact ⟨one_ne_zero, w659114.2⟩

theorem w769685 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : v930451 D z c) {a : PadicAlgCl p} (ha : w231743 c a) (P : Polynomial (PadicAlgCl p))
    (hP : P ≠ 0) :
    H.u a (Polynomial.aeval z P) ≠ 0 ∧ w875373 (H.u a (Polynomial.aeval z P)) = P.roots.count a := by
  have w618899 := (H.place a ha).1
  have hl : H.u a (algebraMap (PadicAlgCl p) F P.leadingCoeff) = 1 :=
    w247169 w618899 (Polynomial.leadingCoeff_ne_zero.2 hP)
  obtain ⟨h0, -, h2⟩ := w052741 (H.u a)
    (P.roots.map fun α => z - algebraMap (PadicAlgCl p) F α) (by
      intro x hx
      obtain ⟨α, -, rfl⟩ := Multiset.mem_map.1 hx
      exact (w585787 H ha α).1)
  rw [w221849, map_mul, hl, one_mul]
  refine ⟨h0, ?_⟩
  rw [h2, Multiset.map_map, ← w301076]
  congr 1
  exact Multiset.map_congr rfl fun α _ => (w585787 H ha α).2

theorem w271177 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : v930451 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : t ≠ 0) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 ∧
      w553964 (H.v a ρ (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  refine ⟨?_, H.norm a ρ t⟩
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact ht

theorem w633620 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : v930451 D z c) (a ρ : PadicAlgCl p) {s t : PadicAlgCl p} (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact lt_of_le_of_ne zero_le' (w271177 H a ρ ht).1.symm
  rw [← not_le]
  intro hle
  rw [w249090 (w271177 H a ρ ht).1 (w271177 H a ρ hs).1,
    (w271177 H a ρ ht).2, (w271177 H a ρ hs).2] at hle
  have := Real.log_lt_log (norm_pos_iff.2 hs) h
  rcases hle with hle | ⟨hle, -⟩ <;> linarith

theorem w329453 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : v930451 D z 0) {ρ : PadicAlgCl p} (hρ : w668408 0 0 ρ) :
    H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  have h := H.w290733 0 ρ hρ Polynomial.X
  rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_one, map_one, map_zero, sub_zero, map_div₀] at h
  have w713276 := (w271177 H 0 ρ hρ.2.1).1
  exact (div_eq_one_iff_eq w713276).1 h

theorem w726236 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : v930451 D z 0) {ρ : PadicAlgCl p} (hρ : w668408 0 0 ρ) (α : PadicAlgCl p) :
    (‖α‖ < ‖ρ‖ → H.v 0 ρ (z - algebraMap (PadicAlgCl p) F α) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ)) ∧
    (‖ρ‖ < ‖α‖ → H.v 0 ρ (z - algebraMap (PadicAlgCl p) F α) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F α)) := by
  have hz := w329453 H hρ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Valuation.map_sub_eq_of_lt_left _ (by rw [hz]; exact w633620 H 0 ρ h), hz]
  · rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hz]; exact w633620 H 0 ρ h)]

theorem w235279 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : v930451 D z 0) (s : Multiset (PadicAlgCl p)) :
    ∃ R : ℝ, R < 1 ∧ ∃ A : ℝ, ∀ ρ, w668408 0 0 ρ → R < ‖ρ‖ →
      H.v 0 ρ (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod ≠ 0 ∧
      w553964 (H.v 0 ρ (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod) =
        A + ((s.filter fun α => ‖α‖ < 1).card : ℝ) * Real.log ‖ρ‖ := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨0, by norm_num, 0, fun ρ _ _ => ?_⟩
    simp [w659114]
  | cons α s ih =>
    obtain ⟨R, hR, A, h⟩ := ih
    by_cases hα : ‖α‖ < 1
    · refine ⟨max R ‖α‖, max_lt hR hα, A, fun ρ hρ hr => ?_⟩
      obtain ⟨h0, h1⟩ := h ρ hρ (lt_of_le_of_lt (le_max_left _ _) hr)
      have hf := (w726236 H hρ α).1 (lt_of_le_of_lt (le_max_right _ _) hr)
      have hc := w271177 H 0 ρ hρ.2.1
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, hf,
        Multiset.filter_cons_of_pos (p := fun α : PadicAlgCl p => ‖α‖ < 1) s hα,
        Multiset.card_cons, (w976604 hc.1 h0).1, hc.2, h1]
      refine ⟨mul_ne_zero hc.1 h0, ?_⟩
      push_cast
      ring
    · refine ⟨R, hR, A + Real.log ‖α‖, fun ρ hρ hr => ?_⟩
      obtain ⟨h0, h1⟩ := h ρ hρ hr
      have hlt : ‖ρ‖ < ‖α‖ := lt_of_lt_of_le hρ.2.2.1 (not_lt.1 hα)
      have hα0 : α ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hlt; exact absurd hlt (not_lt.2 (norm_nonneg ρ))
      have hf := (w726236 H hρ α).2 hlt
      have hc := w271177 H 0 ρ hα0
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, hf,
        Multiset.filter_cons_of_neg (p := fun α : PadicAlgCl p => ‖α‖ < 1) s hα,
        (w976604 hc.1 h0).1, hc.2, h1]
      refine ⟨mul_ne_zero hc.1 h0, ?_⟩
      ring

theorem w601833 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F}
    (H : v930451 D z 0) (P : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) :
    ∃ R : ℝ, R < 1 ∧ ∃ A : ℝ, ∀ ρ, w668408 0 0 ρ → R < ‖ρ‖ →
      H.v 0 ρ (Polynomial.aeval z P) ≠ 0 ∧
      w553964 (H.v 0 ρ (Polynomial.aeval z P)) =
        A + ((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) * Real.log ‖ρ‖ := by
  obtain ⟨R, hR, A, h⟩ := w235279 H P.roots
  refine ⟨R, hR, Real.log ‖P.leadingCoeff‖ + A, fun ρ hρ hr => ?_⟩
  obtain ⟨h0, h1⟩ := h ρ hρ hr
  have hc := w271177 H 0 ρ (Polynomial.leadingCoeff_ne_zero.2 hP)
  rw [w221849, map_mul, (w976604 hc.1 h0).1, hc.2, h1]
  exact ⟨mul_ne_zero hc.1 h0, by ring⟩

theorem w504177 (p : ℕ) [Fact p.Prime] (R : ℝ) (hR : R < 1) :
    ∃ ρ σ : PadicAlgCl p, R < ‖ρ‖ ∧ ‖ρ‖ < ‖σ‖ ∧ ‖σ‖ < 1 ∧ ρ ≠ 0 := by
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have hM : max R 0 < 1 := max_lt hR one_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 hM
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.succ_pos n)
  have w373120 : ‖ρ‖ ^ (n + 1) = ‖x‖ := by rw [← norm_pow, hρ]
  have w401770 : ρ ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_pow (Nat.succ_ne_zero n)] at w373120; linarith
  have w083854 : 0 < ‖ρ‖ := norm_pos_iff.2 w401770
  have w653026 : ‖ρ‖ < 1 := by
    by_contra h
    have : 1 ≤ ‖ρ‖ ^ (n + 1) := one_le_pow₀ (not_lt.1 h)
    linarith
  have w887066 : max R 0 < ‖ρ‖ := by
    by_contra h
    have h1 : ‖ρ‖ ^ (n + 1) ≤ (max R 0) ^ (n + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 h) _
    have h2 : (max R 0) ^ (n + 1) ≤ (max R 0) ^ n :=
      pow_le_pow_of_le_one (le_max_right _ _) hM.le (Nat.le_succ n)
    linarith
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq ρ (n := 2) (by norm_num)
  have w034121 : ‖σ‖ * ‖σ‖ = ‖ρ‖ := by rw [← norm_mul, ← pow_two, hσ]
  have w346004 : 0 < ‖σ‖ := by
    rcases (norm_nonneg σ).lt_or_eq with h | h
    · exact h
    · rw [← h] at w034121; linarith
  have hσ1 : ‖σ‖ < 1 := by nlinarith
  refine ⟨ρ, σ, lt_of_le_of_lt (le_max_left _ _) w887066, ?_, hσ1, w401770⟩
  nlinarith

theorem w763442 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : w289150 l D z c)
    (hc : c = 0) (w : Valuation F Γ) (hw : H.Germ true w) (g : F)
    (hg : ∀ a, w231743 c a → H.u a g ≤ 1) : 0 ≤ w875373 (w g) := by
  subst hc
  by_cases w586492 : g = 0
  · rw [w586492, map_zero, w038007.2]
  obtain ⟨P, Q, h1, h2⟩ := H.split g w586492
  obtain ⟨r, hr1, hr⟩ := hw.2 g w586492
  have hadm : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < 1 → w668408 0 0 ρ := fun ρ h0 h1 =>
    ⟨Or.inr rfl, h0, h1, by rw [norm_zero, max_eq_right (norm_nonneg ρ)]; exact norm_pos_iff.2 h0⟩
  have w573381 : ∀ ρ, w668408 0 0 ρ → Polynomial.aeval z P ≠ 0 ∧ Polynomial.aeval z Q ≠ 0 ∧
      H.v 0 ρ g * H.v 0 ρ (Polynomial.aeval z Q) = H.v 0 ρ (Polynomial.aeval z P) := by
    intro ρ hρ
    have e1 := w635510 _ (h1 0 ρ hρ)
    have hP0 : Polynomial.aeval z P ≠ 0 := by
      intro h0; rw [h0, div_zero, map_zero] at e1; exact zero_ne_one e1
    have w307765 : Polynomial.aeval z Q ≠ 0 := by
      intro h0; rw [h0, mul_zero, zero_div, map_zero] at e1; exact zero_ne_one e1
    rw [map_div₀, map_mul, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hP0)] at e1
    exact ⟨hP0, w307765, e1⟩
  obtain ⟨w873201, w118748, -, w095669, w008367, w981135⟩ := w504177 p 0 one_pos
  obtain ⟨hPz, hQz, -⟩ := w573381 w873201 (hadm w873201 w981135 (w095669.trans w008367))
  have hP : P ≠ 0 := by rintro rfl; exact hPz (map_zero _)
  have hQ : Q ≠ 0 := by rintro rfl; exact hQz (map_zero _)
  have hu : ∀ a, w231743 0 a →
      w875373 (H.u a (Polynomial.aeval z Q)) ≤ w875373 (H.u a (Polynomial.aeval z P)) := by
    intro a ha
    obtain ⟨t, ht, ht'⟩ := h2 a ha
    have w618899 := (H.place a ha).1
    have h1t : (1 + t : PadicAlgCl p) ≠ 0 := by
      intro h0
      have : t = -1 := by linear_combination h0
      rw [this, norm_neg, norm_one] at ht
      exact lt_irrefl _ ht
    have hc1 := w247169 w618899 h1t
    have e : g * Polynomial.aeval z Q / Polynomial.aeval z P =
        (g * Polynomial.aeval z Q / Polynomial.aeval z P - 1 - algebraMap (PadicAlgCl p) F t) +
          algebraMap (PadicAlgCl p) F (1 + t) := by
      rw [map_add, map_one]; ring
    have e1 : H.u a (g * Polynomial.aeval z Q / Polynomial.aeval z P) = 1 := by
      rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc1]; exact ht'), hc1]
    rw [map_div₀, map_mul, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hPz)] at e1
    have hg0 : H.u a g ≠ 0 := (Valuation.ne_zero_iff _).2 w586492
    have w307765 := (w769685 H.tov930451 ha Q hQ).1
    have hs := (w976604 hg0 w307765).2
    rw [e1] at hs
    have w815993 := (w692134 hg0 (w618899.1 g)).1 (hg a ha)
    linarith
  have hle : (Q.roots.filter fun α => ‖α‖ < 1) ≤ (P.roots.filter fun α => ‖α‖ < 1) := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with ha
    · have ha' : w231743 0 a := ⟨ha, Or.inl rfl⟩
      have := hu a ha'
      rw [(w769685 H.tov930451 ha' Q hQ).2, (w769685 H.tov930451 ha' P hP).2] at this
      exact_mod_cast this
    · exact le_rfl
  have hcard := Multiset.card_le_card hle
  obtain ⟨w916794, w586463, AP, hP'⟩ := w601833 H.tov930451 P hP
  obtain ⟨w275361, w582426, w377109, hQ'⟩ := w601833 H.tov930451 Q hQ
  have key : ∀ t : PadicAlgCl p, max r (max w916794 w275361) < ‖t‖ → ‖t‖ < 1 →
      t ≠ 0 → w553964 (w g) + w875373 (w g) * Real.log ‖t‖ = AP - w377109 +
        (((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) -
          ((Q.roots.filter fun α => ‖α‖ < 1).card : ℝ)) * Real.log ‖t‖ := by
    intro t ht w038255 t0
    have hr' : r < ‖t‖ := lt_of_le_of_lt (le_max_left _ _) ht
    have w434995 : w916794 < ‖t‖ :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) ht
    have w265060 : w275361 < ‖t‖ :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) ht
    have w630299 := hadm t t0 w038255
    obtain ⟨-, -, e⟩ := w573381 t w630299
    obtain ⟨hp0, hp1⟩ := hP' t w630299 w434995
    obtain ⟨w190203, w094685⟩ := hQ' t w630299 w265060
    have hg0 : H.v 0 t g ≠ 0 := fun h0 => hp0 (by rw [← e, h0, zero_mul])
    have hm := (w976604 hg0 w190203).1
    rw [e, hp1, w094685] at hm
    have w732136 := hr t w630299 (by rw [if_pos rfl]; exact hr')
    rw [if_pos rfl] at w732136
    linarith
  obtain ⟨ρ, σ, hR, w339470, hσ1, w401770⟩ :=
    w504177 p (max r (max w916794 w275361)) (max_lt hr1 (max_lt w586463 w582426))
  have w732630 : σ ≠ 0 := norm_pos_iff.1 ((norm_nonneg ρ).trans_lt w339470)
  have w750412 := key ρ hR (w339470.trans hσ1) w401770
  have w875864 := key σ (hR.trans w339470) hσ1 w732630
  have w463900 : Real.log ‖ρ‖ < Real.log ‖σ‖ := Real.log_lt_log (norm_pos_iff.2 w401770) w339470
  have w728137 : ((w875373 (w g) : ℝ) - (((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) -
      ((Q.roots.filter fun α => ‖α‖ < 1).card : ℝ))) * (Real.log ‖σ‖ - Real.log ‖ρ‖) = 0 := by
    linear_combination w875864 - w750412
  rcases mul_eq_zero.1 w728137 with h | h
  · have hc' : ((Q.roots.filter fun α => ‖α‖ < 1).card : ℝ) ≤
        ((P.roots.filter fun α => ‖α‖ < 1).card : ℝ) := by exact_mod_cast hcard
    have : (0 : ℝ) ≤ (w875373 (w g) : ℝ) := by linarith
    exact_mod_cast this
  · linarith

theorem w452646 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : v420879 l D)
    (base : Set F) (i : A.I) (hc : A.c i = 0)
    (hz : ∀ a, w231743 (A.c i) a → ∀ g ∈ base, w875373 ((A.H i).u a g) = 0) (w : Valuation F Γ)
    (hw : (A.H i).Germ true w) : A.w682111 base (i, 0) w :=
  ⟨{a | w231743 (A.c i) a}, fun b hb => ⟨hb, fun g hg => hz b hb g hg⟩,
    fun g hg => w763442 (A.H i) hc w hw g hg⟩

namespace w168223

open Polynomial

def w845359 {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (k : ℕ) : Prop :=
  ∀ n, n ≠ k → ‖P.coeff n‖ * r ^ n < ‖P.coeff k‖ * r ^ k

def w260241 {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (k : ℕ) : Prop :=
  P.coeff k ≠ 0 ∧ (∀ n, ‖P.coeff n‖ * r ^ n ≤ ‖P.coeff k‖ * r ^ k) ∧
    ∀ n, n < k → ‖P.coeff n‖ * r ^ n < ‖P.coeff k‖ * r ^ k

theorem w439936 {γ : Γ} (h : γ ≠ 0) (ho : w875373 γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex (w553964 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by
    simp only [w875373, dif_neg h, WithZero.unzero_coe] at ho
    omega
  simp only [w553964, dif_neg h, WithZero.unzero_coe]
  congr 1
  rw [← h2]
  rfl

theorem w901195 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : w875373 γ = 0) (h2 : w875373 δ = 0) :
    γ ≤ δ ↔ w553964 γ ≤ w553964 δ := by
  have e1 := w439936 hγ h1
  have e2 := w439936 hδ h2
  constructor
  · intro h
    rw [e1, e2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff] at h
    simp only [ofLex_toLex] at h
    rcases h with h | h
    · exact h.le
    · exact h.1.le
  · intro h
    rw [e1, e2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff]
    simp only [ofLex_toLex, le_refl, and_true]
    exact lt_or_eq_of_le h

theorem w498303 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} (S : v895175 p (PadicAlgCl p) F D) (d : S.Dir) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) : S.w579066 x ≤ S.w579066 y ↔ w553964 (S.w d x) ≤ w553964 (S.w d y) := by
  rw [w901195 ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)
    (S.w342915 x) (S.w342915 y), ← S.size d x, ← S.size d y]

theorem w430438 {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X])
    (e : PadicAlgCl p) (m : ℕ) :
    (X * derivative F - C e * F).coeff m = ((m : PadicAlgCl p) - e) * F.coeff m := by
  rcases m with _ | m
  · simp
  · rw [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul]
    push_cast
    ring

theorem w547006 {p : ℕ} [Fact p.Prime] (F G : (PadicAlgCl p)[X])
    (e f : PadicAlgCl p) :
    X * derivative (F * G) - C (e + f) * (F * G) =
      (X * derivative F - C e * F) * G + F * (X * derivative G - C f * G) := by
  rw [derivative_mul, C_add]
  ring

theorem w952723 {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X])
    (e : PadicAlgCl p) (n : ℕ) :
    X * derivative (F ^ (n + 1)) - C (((n : PadicAlgCl p) + 1) * e) * F ^ (n + 1) =
      C ((n : PadicAlgCl p) + 1) * F ^ n * (X * derivative F - C e * F) := by
  rw [derivative_pow_succ, C_mul]
  ring

theorem w431209 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (k j : ℕ) :
    X * derivative ((C c * X ^ k) ^ j) -
      C ((j : PadicAlgCl p) * k) * (C c * X ^ k) ^ j = 0 := by
  ext m
  rw [w430438, mul_pow, ← C_pow, ← pow_mul, coeff_C_mul_X_pow, coeff_zero]
  split_ifs with h
  · subst h
    push_cast
    ring
  · ring

theorem w648307 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (k M : ℕ) :
    (C c * X ^ k) ^ M = C (c ^ M) * X ^ (k * M) := by
  rw [mul_pow, ← C_pow, ← pow_mul]

theorem w072031 {p : ℕ} [Fact p.Prime] (T : (PadicAlgCl p)[X]) (a : PadicAlgCl p)
    (e m : ℕ) : (T * (C a * X ^ e)).coeff (m + e) = T.coeff m * a := by
  rw [← mul_assoc, coeff_mul_X_pow, coeff_mul_C]

theorem w385630 {p : ℕ} [Fact p.Prime] (B : (PadicAlgCl p)[X]) (c : PadicAlgCl p)
    (k M j : ℕ) (hj : j < M) :
    (B ^ j * (X * derivative B - C (k : PadicAlgCl p) * B) *
      (C c * X ^ k) ^ (M - 1 - j)).coeff (k * M) = 0 := by
  have key := w547006 (B ^ (j + 1)) ((C c * X ^ k) ^ (M - 1 - j))
    (((j : PadicAlgCl p) + 1) * k) (((M - 1 - j : ℕ) : PadicAlgCl p) * k)
  rw [w952723, w431209, mul_zero, add_zero] at key
  have hsum : ((j : PadicAlgCl p) + 1) * k + ((M - 1 - j : ℕ) : PadicAlgCl p) * k =
      ((k * M : ℕ) : PadicAlgCl p) := by
    have h1 : (M - 1 - j : ℕ) + (j + 1) = M := by omega
    have h2 : ((M - 1 - j : ℕ) : PadicAlgCl p) + ((j : PadicAlgCl p) + 1) = (M : PadicAlgCl p) := by
      exact_mod_cast h1
    push_cast
    linear_combination (k : PadicAlgCl p) * h2
  rw [hsum] at key
  have h0 := congrArg (fun F => F.coeff (k * M)) key
  rw [w430438, sub_self, zero_mul] at h0
  have e2 : C ((j : PadicAlgCl p) + 1) * B ^ j * (X * derivative B - C (k : PadicAlgCl p) * B) *
      (C c * X ^ k) ^ (M - 1 - j) = C ((j : PadicAlgCl p) + 1) * (B ^ j *
        (X * derivative B - C (k : PadicAlgCl p) * B) * (C c * X ^ k) ^ (M - 1 - j)) := by ring
  rw [e2, coeff_C_mul] at h0
  have w713276 : ((j : PadicAlgCl p) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  exact (mul_eq_zero.1 h0.symm).resolve_left w713276

theorem w440669 {p : ℕ} [Fact p.Prime] (B t G : (PadicAlgCl p)[X]) (c : PadicAlgCl p)
    (k M : ℕ) (ht : t = X * derivative B - C (k : PadicAlgCl p) * B)
    (hG : G = ∑ i ∈ Finset.range M, B ^ i * (C c * X ^ k) ^ (M - 1 - i)) :
    (-t * G).coeff (k * M) = 0 := by
  rw [hG, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h := w385630 B c k M i (Finset.mem_range.1 hi)
  have e : -t * (B ^ i * (C c * X ^ k) ^ (M - 1 - i)) =
      -(B ^ i * (X * derivative B - C (k : PadicAlgCl p) * B) * (C c * X ^ k) ^ (M - 1 - i)) := by
    rw [ht]
    ring
  rw [e, coeff_neg, h, neg_zero]

theorem w033528 {p : ℕ} [Fact p.Prime] (P D B t G : (PadicAlgCl p)[X])
    (e : PadicAlgCl p) (M : ℕ) (hD : X * derivative D - C e * D = 0) (hB : B = D - P)
    (ht : t = X * derivative B - C e * B)
    (hG : G = ∑ i ∈ Finset.range M, B ^ i * D ^ (M - 1 - i)) :
    (X * derivative P - C e * P) * D ^ M = P * (-t * G) - t * B ^ M := by
  have hg := geom_sum₂_mul B D M
  rw [← hG] at hg
  have w125360 : t = -(X * derivative P - C e * P) := by
    rw [ht, hB, derivative_sub]
    linear_combination hD
  rw [w125360]
  linear_combination (X * derivative P - C e * P) * hg - ((X * derivative P - C e * P) * G) * hB

theorem w939651 {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) (m : ℝ) (hm : 0 ≤ m) (h : ∀ i ∈ s, ‖f i‖ ≤ m) :
    ‖∑ i ∈ s, f i‖ ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem w012148 {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) (m : ℝ) (hm : 0 < m) (h : ∀ i ∈ s, ‖f i‖ < m) :
    ‖∑ i ∈ s, f i‖ < m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem w010828 {p : ℕ} [Fact p.Prime] (F G : (PadicAlgCl p)[X]) (r : ℝ)
    (hr : 0 < r) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hF : ∀ n, ‖F.coeff n‖ * r ^ n ≤ a)
    (hG : ∀ n, ‖G.coeff n‖ * r ^ n ≤ b) : ∀ n, ‖(F * G).coeff n‖ * r ^ n ≤ a * b := by
  intro n
  rw [coeff_mul, ← le_div_iff₀ (pow_pos hr n)]
  refine w939651 _ _ _ (div_nonneg (mul_nonneg ha hb) (pow_pos hr n).le) ?_
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [le_div_iff₀ (pow_pos hr n), norm_mul, ← hx, pow_add]
  calc ‖F.coeff x.1‖ * ‖G.coeff x.2‖ * (r ^ x.1 * r ^ x.2)
      = (‖F.coeff x.1‖ * r ^ x.1) * (‖G.coeff x.2‖ * r ^ x.2) := by ring
    _ ≤ a * b := mul_le_mul (hF _) (hG _) (by positivity) ha

theorem w639658 {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X]) (r : ℝ)
    (hr : 0 < r) (a : ℝ) (ha : 0 ≤ a) (hF : ∀ n, ‖F.coeff n‖ * r ^ n ≤ a) (m : ℕ) :
    ∀ n, ‖(F ^ m).coeff n‖ * r ^ n ≤ a ^ m := by
  induction m with
  | zero =>
    intro n
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs with h
    · subst h
      simp
    · simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact w010828 _ _ r hr _ _ (pow_nonneg ha m) ha ih hF

theorem w261267 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (k : ℕ) (r : ℝ)
    (hr : 0 < r) : ∀ n, ‖(C c * X ^ k).coeff n‖ * r ^ n ≤ ‖c‖ * r ^ k := by
  intro n
  rw [coeff_C_mul_X_pow]
  split_ifs with h
  · subst h
    exact le_rfl
  · rw [norm_zero, zero_mul]
    positivity

theorem w467559 {p : ℕ} [Fact p.Prime] (F : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r) :
    ∃ j, ∀ n, ‖F.coeff n‖ * r ^ n ≤ ‖F.coeff j‖ * r ^ j := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.range (F.natDegree + 1))
    (fun n => ‖F.coeff n‖ * r ^ n) ⟨0, by simp⟩
  refine ⟨j, fun n => ?_⟩
  by_cases hn : n < F.natDegree + 1
  · exact hj n (Finset.mem_range.2 hn)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]
    positivity

theorem w616703 {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (hP : w845359 P r k) :
    0 < ‖P.coeff k‖ * r ^ k ∧ ∀ n, ‖P.coeff n‖ * r ^ n ≤ ‖P.coeff k‖ * r ^ k := by
  refine ⟨lt_of_le_of_lt (by positivity) (hP (k + 1) (by omega)), fun n => ?_⟩
  rcases eq_or_ne n k with rfl | h
  · exact le_rfl
  · exact (hP n h).le

theorem w216270 {p : ℕ} [Fact p.Prime] (P F : (PadicAlgCl p)[X]) (r : ℝ)
    (hr : 0 < r) (k j : ℕ) (hP : w845359 P r k)
    (hF : ∀ n, ‖F.coeff n‖ * r ^ n ≤ ‖F.coeff j‖ * r ^ j) :
    (∀ n, ‖(P * F).coeff n‖ * r ^ n ≤ ‖(P * F).coeff (k + j)‖ * r ^ (k + j)) ∧
      ‖(P * F).coeff (k + j)‖ * r ^ (k + j) = (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) := by
  obtain ⟨hπ, hle⟩ := w616703 P r hr k hP
  have w108786 := w010828 P F r hr _ _ hπ.le (by positivity) hle hF
  have heq : ‖(P * F).coeff (k + j)‖ * r ^ (k + j) =
      (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) := by
    rcases (show (0 : ℝ) ≤ ‖F.coeff j‖ * r ^ j by positivity).eq_or_lt with h0 | hμ
    · rw [← h0, mul_zero]
      exact le_antisymm (by simpa [← h0] using w108786 (k + j)) (by positivity)
    have hrk : 0 < r ^ (k + j) := pow_pos hr _
    have hmem : (k, j) ∈ Finset.HasAntidiagonal.antidiagonal (k + j) :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have w137697 : ‖P.coeff k * F.coeff j‖ * r ^ (k + j) =
        (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) := by
      rw [norm_mul, pow_add]
      ring
    have w220781 : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (k + j)).erase (k, j),
        P.coeff x.1 * F.coeff x.2‖ < ‖P.coeff k * F.coeff j‖ := by
      have hpos : 0 < ‖P.coeff k * F.coeff j‖ := by
        rw [← mul_lt_mul_iff_of_pos_right hrk, zero_mul, w137697]
        positivity
      refine w012148 _ _ _ hpos fun x hx => ?_
      obtain ⟨w288221, hx⟩ := Finset.mem_erase.1 hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h1 : x.1 ≠ k := by
        intro h
        apply w288221
        ext
        · exact h
        · simp only
          omega
      rw [← mul_lt_mul_iff_of_pos_right hrk, w137697, norm_mul, ← hx, pow_add]
      calc ‖P.coeff x.1‖ * ‖F.coeff x.2‖ * (r ^ x.1 * r ^ x.2)
          = (‖P.coeff x.1‖ * r ^ x.1) * (‖F.coeff x.2‖ * r ^ x.2) := by ring
        _ ≤ (‖P.coeff x.1‖ * r ^ x.1) * (‖F.coeff j‖ * r ^ j) :=
          mul_le_mul_of_nonneg_left (hF _) (by positivity)
        _ < (‖P.coeff k‖ * r ^ k) * (‖F.coeff j‖ * r ^ j) :=
          mul_lt_mul_of_pos_right (hP _ h1) hμ
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm w220781.ne', max_eq_left w220781.le, w137697]
  exact ⟨fun n => heq ▸ w108786 n, heq⟩

theorem w494121 {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (hP : w845359 P r k) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧
      ∀ n, n ≠ k → ‖P.coeff n‖ * r ^ n ≤ δ * (‖P.coeff k‖ * r ^ k) := by
  have hπ := (w616703 P r hr k hP).1
  by_cases hs : ((Finset.range (P.natDegree + 1)).erase k).Nonempty
  · obtain ⟨n0, w143865, hmax⟩ := Finset.exists_max_image _ (fun n => ‖P.coeff n‖ * r ^ n) hs
    have w533853 : n0 ≠ k := Finset.ne_of_mem_erase w143865
    refine ⟨(‖P.coeff n0‖ * r ^ n0) / (‖P.coeff k‖ * r ^ k), by positivity,
      (div_lt_one hπ).2 (hP n0 w533853), fun n hn => ?_⟩
    rw [div_mul_cancel₀ _ hπ.ne']
    by_cases hn' : n < P.natDegree + 1
    · exact hmax n (Finset.mem_erase.2 ⟨hn, Finset.mem_range.2 hn'⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]
      positivity
  · refine ⟨0, le_refl _, one_pos, fun n hn => ?_⟩
    rw [zero_mul]
    by_cases hn' : n < P.natDegree + 1
    · exact absurd ⟨n, Finset.mem_erase.2 ⟨hn, Finset.mem_range.2 hn'⟩⟩ hs
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]

theorem w288331 {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ n, n ≠ k → ‖P.coeff n‖ * r ^ n ≤ δ * (‖P.coeff k‖ * r ^ k)) :
    (∀ n, ‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n ≤ δ * (‖P.coeff k‖ * r ^ k)) ∧
      ∀ n, ‖(X * derivative (C (P.coeff k) * X ^ k - P) -
        C (k : PadicAlgCl p) * (C (P.coeff k) * X ^ k - P)).coeff n‖ * r ^ n ≤
          δ * (‖P.coeff k‖ * r ^ k) := by
  have h1 : ∀ n, ‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n ≤
      δ * (‖P.coeff k‖ * r ^ k) := by
    intro n
    rw [coeff_sub, coeff_C_mul_X_pow]
    split_ifs with hn
    · subst hn
      rw [sub_self, norm_zero, zero_mul]
      positivity
    · rw [zero_sub, norm_neg]
      exact h n hn
  refine ⟨h1, fun n => ?_⟩
  rw [w430438, norm_mul]
  have hn1 : ‖(n : PadicAlgCl p) - (k : PadicAlgCl p)‖ ≤ 1 := by
    have e : (n : PadicAlgCl p) - (k : PadicAlgCl p) = (((n : ℤ) - k : ℤ) : PadicAlgCl p) := by
      push_cast
      ring
    rw [e]
    exact IsUltrametricDist.norm_intCast_le_one _ _
  calc _ = ‖(n : PadicAlgCl p) - (k : PadicAlgCl p)‖ *
        (‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n) := by ring
    _ ≤ 1 * (‖(C (P.coeff k) * X ^ k - P).coeff n‖ * r ^ n) := by gcongr
    _ ≤ _ := by
      rw [one_mul]
      exact h1 n

theorem w250008 {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k k' : ℕ) (hP : w845359 P r k) (hQ : w845359 Q r k') (τ : PadicAlgCl p) :
    ∃ n, ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ * (‖P.coeff k‖ * r ^ k) *
        (‖Q.coeff k'‖ * r ^ k') ≤
      ‖(X * derivative P * Q - X * derivative Q * P - C τ * P * Q).coeff n‖ * r ^ n := by
  obtain ⟨σ, hσ⟩ : ∃ σ : PadicAlgCl p, σ = (k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ :=
    ⟨_, rfl⟩
  rw [← hσ]
  rcases eq_or_ne σ 0 with w732630 | w732630
  · refine ⟨0, ?_⟩
    rw [w732630, norm_zero, zero_mul, zero_mul]
    positivity
  have w346004 : 0 < ‖σ‖ := norm_pos_iff.2 w732630
  obtain ⟨w635700, w727780⟩ := w616703 P r hr k hP
  obtain ⟨w899444, w901777⟩ := w616703 Q r hr k' hQ
  obtain ⟨w930011, hδ1, w855776, hdP⟩ := w494121 P r hr k hP
  obtain ⟨w196474, hδ2, w513000, w049608⟩ := w494121 Q r hr k' hQ
  have w885708 : max w930011 w196474 < 1 := max_lt w855776 w513000
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one w346004 w885708
  have w522544 : 0 ≤ max w930011 w196474 := le_max_of_le_left hδ1
  obtain ⟨w523364, htP⟩ := w288331 P r hr k _ w522544 fun n hn =>
    (hdP n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) w635700.le)
  obtain ⟨w959584, w351318⟩ := w288331 Q r hr k' _ w522544 fun n hn =>
    (w049608 n hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) w899444.le)
  obtain ⟨δ, w285423⟩ : ∃ x : ℝ, x = max w930011 w196474 := ⟨_, rfl⟩
  rw [← w285423] at hM w522544 w885708 w523364 htP w959584 w351318
  obtain ⟨w237965, w106510⟩ : ∃ x : ℝ, x = ‖P.coeff k‖ * r ^ k := ⟨_, rfl⟩
  rw [← w106510] at w635700 w727780 w523364 htP ⊢
  obtain ⟨πQ, w476894⟩ : ∃ x : ℝ, x = ‖Q.coeff k'‖ * r ^ k' := ⟨_, rfl⟩
  rw [← w476894] at w899444 w901777 w959584 w351318 ⊢
  obtain ⟨w319061, w758293⟩ : ∃ D, D = C (P.coeff k) * X ^ k := ⟨_, rfl⟩
  obtain ⟨w721935, w655617⟩ : ∃ D, D = C (Q.coeff k') * X ^ k' := ⟨_, rfl⟩
  rw [← w758293] at w523364 htP
  rw [← w655617] at w959584 w351318
  obtain ⟨w380002, w638418⟩ : ∃ B, B = w319061 - P := ⟨_, rfl⟩
  obtain ⟨w656049, w898619⟩ : ∃ B, B = w721935 - Q := ⟨_, rfl⟩
  rw [← w638418] at w523364 htP
  rw [← w898619] at w959584 w351318
  obtain ⟨w801325, w213411⟩ : ∃ t, t = X * derivative w380002 - C (k : PadicAlgCl p) * w380002 := ⟨_, rfl⟩
  obtain ⟨w182585, w380931⟩ : ∃ t, t = X * derivative w656049 - C (k' : PadicAlgCl p) * w656049 := ⟨_, rfl⟩
  rw [← w213411] at htP
  rw [← w380931] at w351318
  obtain ⟨GP, w282145⟩ : ∃ G, G = ∑ i ∈ Finset.range M, w380002 ^ i * w319061 ^ (M - 1 - i) := ⟨_, rfl⟩
  obtain ⟨w872068, w202065⟩ : ∃ G, G = ∑ i ∈ Finset.range M, w656049 ^ i * w721935 ^ (M - 1 - i) := ⟨_, rfl⟩
  have w967363 : X * derivative w319061 - C (k : PadicAlgCl p) * w319061 = 0 := by
    have h := w431209 (P.coeff k) k 1
    simp only [pow_one, Nat.cast_one, one_mul] at h
    rw [w758293]
    exact h
  have w699658 : X * derivative w721935 - C (k' : PadicAlgCl p) * w721935 = 0 := by
    have h := w431209 (Q.coeff k') k' 1
    simp only [pow_one, Nat.cast_one, one_mul] at h
    rw [w655617]
    exact h
  have w828444 := w033528 P w319061 w380002 w801325 GP (k : PadicAlgCl p) M w967363 w638418 w213411 w282145
  have w340350 := w033528 Q w721935 w656049 w182585 w872068 (k' : PadicAlgCl p) M w699658 w898619 w380931 w202065
  have w590931 : (-w801325 * GP).coeff (k * M) = 0 :=
    w440669 w380002 w801325 GP (P.coeff k) k M w213411 (by rw [w282145, w758293])
  have w125022 : (-w182585 * w872068).coeff (k' * M) = 0 :=
    w440669 w656049 w182585 w872068 (Q.coeff k') k' M w380931 (by rw [w202065, w655617])
  obtain ⟨Z, w512847⟩ : ∃ Z, Z = (-w801325 * GP) * w721935 ^ M - (-w182585 * w872068) * w319061 ^ M +
      C σ * (w319061 ^ M * w721935 ^ M) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = -(Q * w721935 ^ M * (w801325 * w380002 ^ M)) + P * w319061 ^ M * (w182585 * w656049 ^ M) :=
    ⟨_, rfl⟩
  have hN : (X * derivative P * Q - X * derivative Q * P - C τ * P * Q) * (w319061 ^ M * w721935 ^ M) =
      P * (Q * Z) + E := by
    have w994122 : C τ = C (k : PadicAlgCl p) - C (k' : PadicAlgCl p) - C σ := by
      rw [hσ, C_sub, C_sub]
      ring
    rw [w512847, hE, w994122]
    linear_combination (Q * w721935 ^ M) * w828444 - (P * w319061 ^ M) * w340350
  have w903836 : w319061 ^ M = C (P.coeff k ^ M) * X ^ (k * M) := by
    rw [w758293, w648307]
  have w742321 : w721935 ^ M = C (Q.coeff k' ^ M) * X ^ (k' * M) := by
    rw [w655617, w648307]
  have w796781 : Z.coeff (k * M + k' * M) = σ * (P.coeff k ^ M * Q.coeff k' ^ M) := by
    have w694113 : C σ * (w319061 ^ M * w721935 ^ M) =
        C (σ * (P.coeff k ^ M * Q.coeff k' ^ M)) * X ^ (k * M + k' * M) := by
      rw [w903836, w742321, pow_add, C_mul, C_mul]
      ring
    rw [w512847, coeff_add, coeff_sub, w694113, coeff_C_mul_X_pow, if_pos rfl, w742321,
      w072031, w590931, zero_mul, w903836, add_comm (k * M) (k' * M),
      w072031, w125022, zero_mul, sub_zero, zero_add]
  obtain ⟨w271445, hj0⟩ := w467559 Z r hr
  have hμ : ‖σ‖ * (w237965 ^ M * πQ ^ M) ≤ ‖Z.coeff w271445‖ * r ^ w271445 := by
    refine le_trans (le_of_eq ?_) (hj0 (k * M + k' * M))
    rw [w796781, w106510, w476894, norm_mul, norm_mul, norm_pow, norm_pow, pow_add, pow_mul, pow_mul]
    ring
  have w931902 : 0 < w237965 ^ M * πQ ^ M := mul_pos (pow_pos w635700 M) (pow_pos w899444 M)
  have w714569 : 0 < ‖Z.coeff w271445‖ * r ^ w271445 := lt_of_lt_of_le (mul_pos w346004 w931902) hμ
  have w692474 := w216270 Q Z r hr k' w271445 hQ hj0
  have w055396 := w216270 P (Q * Z) r hr k (k' + w271445) hP w692474.1
  have w619423 : ‖(P * (Q * Z)).coeff (k + (k' + w271445))‖ * r ^ (k + (k' + w271445)) =
      w237965 * (πQ * (‖Z.coeff w271445‖ * r ^ w271445)) := by
    rw [w055396.2, w692474.2, w106510, w476894]
  have w761119 : ∀ n, ‖(w319061 ^ M).coeff n‖ * r ^ n ≤ w237965 ^ M :=
    w639658 w319061 r hr _ w635700.le (by rw [w758293, w106510]; exact w261267 _ _ r hr) M
  have w661754 : ∀ n, ‖(w721935 ^ M).coeff n‖ * r ^ n ≤ πQ ^ M :=
    w639658 w721935 r hr _ w899444.le (by rw [w655617, w476894]; exact w261267 _ _ r hr) M
  have hsP : 0 ≤ δ * w237965 := mul_nonneg w522544 w635700.le
  have w034466 : 0 ≤ δ * πQ := mul_nonneg w522544 w899444.le
  have w953359 := w639658 w380002 r hr _ hsP w523364 M
  have w070521 := w639658 w656049 r hr _ w034466 w959584 M
  have h1 := w010828 _ _ r hr _ _ (mul_nonneg w899444.le (pow_nonneg w899444.le M))
    (mul_nonneg hsP (pow_nonneg hsP M))
    (w010828 Q (w721935 ^ M) r hr _ _ w899444.le (pow_nonneg w899444.le M) w901777 w661754)
    (w010828 w801325 (w380002 ^ M) r hr _ _ hsP (pow_nonneg hsP M) htP w953359)
  have h2 := w010828 _ _ r hr _ _ (mul_nonneg w635700.le (pow_nonneg w635700.le M))
    (mul_nonneg w034466 (pow_nonneg w034466 M))
    (w010828 P (w319061 ^ M) r hr _ _ w635700.le (pow_nonneg w635700.le M) w727780 w761119)
    (w010828 w182585 (w656049 ^ M) r hr _ _ w034466 (pow_nonneg w034466 M) w351318 w070521)
  have w148147 : ∀ n, ‖E.coeff n‖ * r ^ n ≤ δ ^ (M + 1) * (w237965 * πQ) ^ (M + 1) := by
    intro n
    have e1 : πQ * πQ ^ M * (δ * w237965 * (δ * w237965) ^ M) = δ ^ (M + 1) * (w237965 * πQ) ^ (M + 1) := by
      ring
    have e2 : w237965 * w237965 ^ M * (δ * πQ * (δ * πQ) ^ M) = δ ^ (M + 1) * (w237965 * πQ) ^ (M + 1) := by
      ring
    have hr' := pow_pos hr n
    rw [hE, coeff_add, coeff_neg, ← le_div_iff₀ hr']
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
    · rw [norm_neg, le_div_iff₀ hr', ← e1]
      exact h1 n
    · rw [le_div_iff₀ hr', ← e2]
      exact h2 n
  have hpq : 0 < w237965 * πQ := mul_pos w635700 w899444
  have hgt : ‖E.coeff (k + (k' + w271445))‖ * r ^ (k + (k' + w271445)) <
      ‖(P * (Q * Z)).coeff (k + (k' + w271445))‖ * r ^ (k + (k' + w271445)) := by
    rw [w619423]
    calc ‖E.coeff (k + (k' + w271445))‖ * r ^ (k + (k' + w271445))
        ≤ δ ^ (M + 1) * (w237965 * πQ) ^ (M + 1) := w148147 _
      _ ≤ δ ^ M * (w237965 * πQ) ^ (M + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one w522544 w885708.le (Nat.le_succ M))
            (pow_pos hpq _).le
      _ < ‖σ‖ * (w237965 * πQ) ^ (M + 1) := mul_lt_mul_of_pos_right hM (pow_pos hpq _)
      _ = w237965 * (πQ * (‖σ‖ * (w237965 ^ M * πQ ^ M))) := by ring
      _ ≤ w237965 * (πQ * (‖Z.coeff w271445‖ * r ^ w271445)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ w899444.le) w635700.le
  have hlt : ‖E.coeff (k + (k' + w271445))‖ < ‖(P * (Q * Z)).coeff (k + (k' + w271445))‖ :=
    lt_of_mul_lt_mul_right hgt (pow_pos hr _).le
  have w907733 : ‖((X * derivative P * Q - X * derivative Q * P - C τ * P * Q) *
      (w319061 ^ M * w721935 ^ M)).coeff (k + (k' + w271445))‖ = ‖(P * (Q * Z)).coeff (k + (k' + w271445))‖ := by
    rw [hN, coeff_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
      max_eq_left hlt.le]
  have w065424 : w319061 ^ M * w721935 ^ M =
      C (P.coeff k ^ M * Q.coeff k' ^ M) * X ^ (k * M + k' * M) := by
    rw [w903836, w742321, pow_add, C_mul]
    ring
  rw [w065424, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C] at w907733
  split_ifs at w907733 with hle
  · refine ⟨k + (k' + w271445) - (k * M + k' * M), ?_⟩
    have ha : ‖P.coeff k ^ M * Q.coeff k' ^ M‖ * r ^ (k * M + k' * M) = w237965 ^ M * πQ ^ M := by
      rw [w106510, w476894, norm_mul, norm_pow, norm_pow, pow_add, pow_mul, pow_mul]
      ring
    have hsplit : r ^ (k + (k' + w271445)) =
        r ^ (k + (k' + w271445) - (k * M + k' * M)) * r ^ (k * M + k' * M) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    refine le_of_mul_le_mul_right ?_ w931902
    calc ‖σ‖ * w237965 * πQ * (w237965 ^ M * πQ ^ M) = w237965 * (πQ * (‖σ‖ * (w237965 ^ M * πQ ^ M))) := by ring
      _ ≤ w237965 * (πQ * (‖Z.coeff w271445‖ * r ^ w271445)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ w899444.le) w635700.le
      _ = ‖(P * (Q * Z)).coeff (k + (k' + w271445))‖ * r ^ (k + (k' + w271445)) := w619423.symm
      _ = _ := by
          rw [← w907733, norm_mul, hsplit, ← ha]
          ring
  · exfalso
    rw [norm_zero] at w907733
    have hpos : 0 < ‖(P * (Q * Z)).coeff (k + (k' + w271445))‖ * r ^ (k + (k' + w271445)) := by
      rw [w619423]
      exact mul_pos w635700 (mul_pos w899444 w714569)
    rw [← w907733, zero_mul] at hpos
    exact lt_irrefl _ hpos

theorem w864655 {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k : ℕ) (hP : w260241 P r k) : ∀ᶠ r' in nhdsWithin r (Set.Iio r),
      w845359 P r' k := by
  obtain ⟨hk, hmax, w800715⟩ := hP
  have w306636 : 0 < ‖P.coeff k‖ := norm_pos_iff.2 hk
  have w984677 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), 0 < r' :=
    nhdsWithin_le_nhds (eventually_gt_nhds hr)
  have h1 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), 0 < r' ∧ r' < r :=
    w984677.and self_mem_nhdsWithin
  have h2 : ∀ᶠ r' in nhdsWithin r (Set.Iio r),
      ∀ n ∈ Finset.range k, ‖P.coeff n‖ * r' ^ n < ‖P.coeff k‖ * r' ^ k := by
    rw [Filter.eventually_all_finset]
    intro n hn
    apply nhdsWithin_le_nhds
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
      (w800715 n (Finset.mem_range.1 hn))
  filter_upwards [h1, h2] with r' h1 h2 n hn
  obtain ⟨h0, hlt⟩ := h1
  rcases lt_trichotomy n k with h | h | h
  · exact h2 n (Finset.mem_range.2 h)
  · exact absurd h hn
  · have w190203 : 0 < r' / r := div_pos h0 hr
    have w094685 : r' / r < 1 := (div_lt_one hr).2 hlt
    have e : ∀ m : ℕ, r' ^ m = r ^ m * (r' / r) ^ m := fun m => by
      rw [← mul_pow]
      congr 1
      field_simp
    have w985840 : (r' / r) ^ n < (r' / r) ^ k := pow_lt_pow_right_of_lt_one₀ w190203 w094685 h
    rw [e n, e k, ← mul_assoc, ← mul_assoc]
    calc ‖P.coeff n‖ * r ^ n * (r' / r) ^ n ≤ ‖P.coeff k‖ * r ^ k * (r' / r) ^ n :=
          mul_le_mul_of_nonneg_right (hmax n) (by positivity)
      _ < ‖P.coeff k‖ * r ^ k * (r' / r) ^ k := mul_lt_mul_of_pos_left w985840 (by positivity)

theorem w853283 {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (k k' : ℕ) (hP : w260241 P r k) (hQ : w260241 Q r k') (τ : PadicAlgCl p) :
    ∃ n, ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ * (‖P.coeff k‖ * r ^ k) *
        (‖Q.coeff k'‖ * r ^ k') ≤
      ‖(X * derivative P * Q - X * derivative Q * P - C τ * P * Q).coeff n‖ * r ^ n := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  generalize hN : X * derivative P * Q - X * derivative Q * P - C τ * P * Q = N at hcon
  have w967363 : 0 < ‖P.coeff k‖ := norm_pos_iff.2 hP.1
  have w699658 : 0 < ‖Q.coeff k'‖ := norm_pos_iff.2 hQ.1
  have hpos := lt_of_le_of_lt (by positivity) (hcon 0)
  have hc : 0 < ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ := by
    rcases (norm_nonneg ((k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ)).lt_or_eq with h | h
    · exact h
    · rw [← h] at hpos
      simp at hpos
  have h1 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), 0 < r' :=
    nhdsWithin_le_nhds (eventually_gt_nhds hr)
  have h2 : ∀ᶠ r' in nhdsWithin r (Set.Iio r), ∀ n ∈ Finset.range (N.natDegree + 1),
      ‖N.coeff n‖ * r' ^ n < ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ *
        (‖P.coeff k‖ * r' ^ k) * (‖Q.coeff k'‖ * r' ^ k') := by
    rw [Filter.eventually_all_finset]
    intro n _
    apply nhdsWithin_le_nhds
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (hcon n)
  obtain ⟨r', h0, h2, w110546, w469865⟩ :=
    (h1.and (h2.and ((w864655 P r hr k hP).and
      (w864655 Q r hr k' hQ)))).exists
  obtain ⟨n, hn⟩ := w250008 P Q r' h0 k k' w110546 w469865 τ
  rw [hN] at hn
  by_cases hnd : n ≤ N.natDegree
  · exact absurd hn (not_le.2 (h2 n (Finset.mem_range.2 (by omega))))
  · rw [coeff_eq_zero_of_natDegree_lt (p := N) (by omega), norm_zero, zero_mul] at hn
    have : 0 < ‖(k : PadicAlgCl p) - (k' : PadicAlgCl p) - τ‖ *
        (‖P.coeff k‖ * r' ^ k) * (‖Q.coeff k'‖ * r' ^ k') := by positivity
    linarith

theorem w291675 {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (hP : P ≠ 0)
    {r : ℝ} (hr : 0 < r) : ∃ k, w260241 P r k := by
  obtain ⟨n0, w143865, hmax⟩ := P.support.exists_max_image (fun n => ‖P.coeff n‖ * r ^ n)
    (Polynomial.nonempty_support_iff.2 hP)
  have hpos : 0 < ‖P.coeff n0‖ * r ^ n0 :=
    mul_pos (norm_pos_iff.2 (Polynomial.mem_support_iff.1 w143865)) (pow_pos hr _)
  have w264725 : ∀ m, ‖P.coeff m‖ * r ^ m ≤ ‖P.coeff n0‖ * r ^ n0 := by
    intro m
    by_cases hm : P.coeff m = 0
    · rw [hm, norm_zero, zero_mul]
      exact hpos.le
    · exact hmax m (Polynomial.mem_support_iff.2 hm)
  have hex : ∃ n, ∀ m, ‖P.coeff m‖ * r ^ m ≤ ‖P.coeff n‖ * r ^ n := ⟨n0, w264725⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun n hn => ?_⟩
  · intro h0
    have h1 := Nat.find_spec hex n0
    rw [h0, norm_zero, zero_mul] at h1
    exact absurd h1 (not_le.2 hpos)
  · by_contra hlt
    push_neg at hlt
    exact absurd (Nat.find_min' hex fun m => (Nat.find_spec hex m).trans hlt) (not_le.2 hn)

theorem w823689 {p : ℕ} [Fact p.Prime] {P : (PadicAlgCl p)[X]} {r : ℝ} {a b : ℕ}
    (ha : w260241 P r a) (hb : w260241 P r b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd (hb.2.2 a h) (not_lt.2 (ha.2.1 b))
  · exact h
  · exact absurd (ha.2.2 b h) (not_lt.2 (hb.2.1 a))

theorem w952335 {p : ℕ} [Fact p.Prime] {P : (PadicAlgCl p)[X]} {r : ℝ} (hr : 0 < r)
    {k : ℕ} (h : w845359 P r k) : w260241 P r k := by
  have hpos : 0 < ‖P.coeff k‖ * r ^ k :=
    lt_of_le_of_lt (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)) (h (k + 1) (by omega))
  refine ⟨fun h0 => ?_, fun n => ?_, fun n hn => h n (by omega)⟩
  · rw [h0, norm_zero, zero_mul] at hpos
    exact lt_irrefl _ hpos
  · rcases eq_or_ne n k with rfl | hn
    · exact le_rfl
    · exact (h n hn).le

theorem w877377 {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) (h : ∀ x ∈ s, ‖f x‖ * t < c) :
    ‖∑ x ∈ s, f x‖ * t < c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  · obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle ht) (h x hx)

theorem w642134 {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) (h : ∀ x ∈ s, ‖f x‖ * t ≤ c) :
    ‖∑ x ∈ s, f x‖ * t ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  · obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact le_trans (mul_le_mul_of_nonneg_right hle ht) (h x hx)

theorem w115951 {p : ℕ} [Fact p.Prime] (A B : (PadicAlgCl p)[X]) (r : ℝ) (n : ℕ)
    (x : ℕ × ℕ) (hx : x ∈ Finset.HasAntidiagonal.antidiagonal n) :
    ‖A.coeff x.1 * B.coeff x.2‖ * r ^ n =
      (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2) := by
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, norm_mul, pow_add]
  ring

theorem w116355 {p : ℕ} [Fact p.Prime] {A B : (PadicAlgCl p)[X]} {r : ℝ} (hr : 0 < r)
    {a b : ℕ} (hA : w260241 A r a) (hB : w260241 B r b) :
    w260241 (A * B) r (a + b) ∧
      ‖(A * B).coeff (a + b)‖ * r ^ (a + b) = (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
  classical
  have w091560 : 0 < ‖A.coeff a‖ * r ^ a := mul_pos (norm_pos_iff.2 hA.1) (pow_pos hr _)
  have w860498 : 0 < ‖B.coeff b‖ * r ^ b := mul_pos (norm_pos_iff.2 hB.1) (pow_pos hr _)
  have hnA : ∀ i, 0 ≤ ‖A.coeff i‖ * r ^ i := fun i =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have hnB : ∀ i, 0 ≤ ‖B.coeff i‖ * r ^ i := fun i =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have hlt : ∀ x : ℕ × ℕ, (x.1 < a ∨ x.2 < b) →
      (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2) <
        (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
    rintro x (h | h)
    · calc (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2)
          ≤ (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff b‖ * r ^ b) :=
            mul_le_mul_of_nonneg_left (hB.2.1 _) (hnA _)
        _ < _ := mul_lt_mul_of_pos_right (hA.2.2 _ h) w860498
    · calc (‖A.coeff x.1‖ * r ^ x.1) * (‖B.coeff x.2‖ * r ^ x.2)
          ≤ (‖A.coeff a‖ * r ^ a) * (‖B.coeff x.2‖ * r ^ x.2) :=
            mul_le_mul_of_nonneg_right (hA.2.1 _) (hnB _)
        _ < _ := mul_lt_mul_of_pos_left (hB.2.2 _ h) w091560
  have htop : ‖(A * B).coeff (a + b)‖ * r ^ (a + b) =
      (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
    have hmem : ((a, b) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal (a + b) :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have w220781 : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (a + b)).erase (a, b),
        A.coeff x.1 * B.coeff x.2‖ *
        r ^ (a + b) < (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := by
      refine w877377 _ _ (pow_nonneg hr.le _) (mul_pos w091560 w860498) fun x hx => ?_
      obtain ⟨w713276, hx⟩ := Finset.mem_erase.1 hx
      rw [w115951 A B r _ x hx]
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      refine hlt x ?_
      by_contra hc
      push_neg at hc
      exact w713276 (Prod.ext (by omega) (by omega))
    have w137697 : ‖A.coeff a * B.coeff b‖ * r ^ (a + b) =
        (‖A.coeff a‖ * r ^ a) * (‖B.coeff b‖ * r ^ b) := w115951 A B r _ (a, b) hmem
    have w462571 : 0 < r ^ (a + b) := pow_pos hr _
    have w713276 : ‖A.coeff a * B.coeff b‖ ≠
        ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (a + b)).erase (a, b),
          A.coeff x.1 * B.coeff x.2‖ := by
      intro he
      rw [he] at w137697
      rw [w137697] at w220781
      exact lt_irrefl _ w220781
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm w713276, max_eq_left]
    · exact w137697
    · rw [← w137697] at w220781
      exact (lt_of_mul_lt_mul_right w220781 w462571.le).le
  refine ⟨⟨fun h0 => ?_, fun n => ?_, fun n hn => ?_⟩, htop⟩
  · rw [h0, norm_zero, zero_mul] at htop
    exact absurd htop (ne_of_lt (mul_pos w091560 w860498))
  · rw [htop, Polynomial.coeff_mul]
    refine w642134 _ _ (pow_nonneg hr.le _) (mul_pos w091560 w860498).le fun x hx => ?_
    rw [w115951 A B r _ x hx]
    exact mul_le_mul (hA.2.1 _) (hB.2.1 _) (hnB _) w091560.le
  · rw [htop, Polynomial.coeff_mul]
    refine w877377 _ _ (pow_nonneg hr.le _) (mul_pos w091560 w860498) fun x hx => ?_
    rw [w115951 A B r _ x hx]
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    refine hlt x ?_
    by_contra hc
    push_neg at hc
    omega

theorem w042755 {p : ℕ} [Fact p.Prime] {A E : (PadicAlgCl p)[X]} {r : ℝ} (hr : 0 < r)
    {m : ℕ} (hA : w260241 A r m) (hE : ∀ n, ‖E.coeff n‖ * r ^ n < ‖A.coeff m‖ * r ^ m) :
    w260241 (A + E) r m := by
  have w462571 : ∀ n, 0 ≤ r ^ n := fun n => pow_nonneg hr.le n
  have hM : 0 < ‖A.coeff m‖ * r ^ m := mul_pos (norm_pos_iff.2 hA.1) (pow_pos hr _)
  have hbound : ∀ n, ‖(A + E).coeff n‖ * r ^ n ≤
      max (‖A.coeff n‖ * r ^ n) (‖E.coeff n‖ * r ^ n) := by
    intro n
    rw [Polynomial.coeff_add, ← max_mul_of_nonneg _ _ (w462571 n)]
    exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (w462571 n)
  have w132949 : ‖E.coeff m‖ < ‖A.coeff m‖ := lt_of_mul_lt_mul_right (hE m) (w462571 m)
  have htop : ‖(A + E).coeff m‖ = ‖A.coeff m‖ := by
    rw [Polynomial.coeff_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt w132949),
      max_eq_left w132949.le]
  refine ⟨fun h0 => ?_, fun n => ?_, fun n hn => ?_⟩
  · rw [h0, norm_zero] at htop
    exact hA.1 (norm_eq_zero.1 htop.symm)
  · rw [htop]
    exact (hbound n).trans (max_le (hA.2.1 n) (hE n).le)
  · rw [htop]
    exact (hbound n).trans_lt (max_lt (hA.2.2 n hn) (hE n))

theorem w273973 {p : ℕ} [Fact p.Prime] (P0 w828684 P Q : (PadicAlgCl p)[X]) (r : ℝ) (hr : 0 < r)
    (w450000 w805103 : ℕ) (hP0 : w845359 P0 r w450000) (w307765 : w845359 w828684 r w805103)
    (w337904 : ∃ j, ∀ n, ‖(P * w828684 - P0 * Q).coeff n‖ * r ^ n < ‖(P0 * Q).coeff j‖ * r ^ j) :
    ∃ k k', w260241 P r k ∧ w260241 Q r k' ∧ (k : ℤ) - k' = (w450000 : ℤ) - w805103 := by
  obtain ⟨j, hj⟩ := w337904
  have hQ : Q ≠ 0 := by
    rintro rfl
    have h0 := hj 0
    rw [mul_zero, Polynomial.coeff_zero, norm_zero, zero_mul] at h0
    exact absurd h0 (not_lt.2 (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)))
  have w407867 : P ≠ 0 := by
    rintro rfl
    have h0 := hj j
    rw [zero_mul, zero_sub, Polynomial.coeff_neg, norm_neg] at h0
    exact lt_irrefl _ h0
  obtain ⟨k', hk'⟩ := w291675 Q hQ hr
  obtain ⟨k, hk⟩ := w291675 P w407867 hr
  have h1 := (w116355 hr (w952335 hr hP0) hk').1
  have h2 := w042755 hr h1 fun n => (hj n).trans_le (h1.2.1 j)
  rw [show P0 * Q + (P * w828684 - P0 * Q) = P * w828684 by ring] at h2
  have h3 := (w116355 hr hk (w952335 hr w307765)).1
  have he := w823689 h2 h3
  exact ⟨k, k', hk, hk', by omega⟩

theorem w277448 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c)
    (ρ : PadicAlgCl p) (hρ : w668408 c 0 ρ) (P : (PadicAlgCl p)[X]) :
    (∀ n, H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) ≤ H.v 0 ρ (aeval z P)) ∧
      ∃ n, H.v 0 ρ (aeval z P) = H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) := by
  have w401770 : ρ ≠ 0 := hρ.2.1
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]; exact w401770
  have w639332 : ∀ n, (P.comp (C ρ * X)).coeff n = P.coeff n * ρ ^ n := fun n =>
    comp_C_mul_X_coeff
  have heval : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
      (P.comp (C ρ * X)) = aeval z P := by
    rw [aeval_comp]
    congr 1
    simp only [map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    field_simp
  have hg := H.w290733 0 ρ hρ (P.comp (C ρ * X))
  rw [heval] at hg
  refine ⟨fun n => ?_, ?_⟩
  · rw [hg, ← w639332 n]
    by_cases hn : n ∈ (P.comp (C ρ * X)).support
    · exact Finset.le_sup (f := fun n => H.v 0 ρ
        (algebraMap (PadicAlgCl p) F ((P.comp (C ρ * X)).coeff n))) hn
    · rw [notMem_support_iff.mp hn]
      simp
  · rcases (P.comp (C ρ * X)).support.eq_empty_or_nonempty with he | w713276
    · refine ⟨0, ?_⟩
      have h0 : P.comp (C ρ * X) = 0 := support_eq_empty.mp he
      rw [hg, he, Finset.sup_empty, ← w639332 0, h0]
      simp
    · obtain ⟨n, -, he⟩ := Finset.exists_mem_eq_sup _ w713276 (fun n => H.v 0 ρ
        (algebraMap (PadicAlgCl p) F ((P.comp (C ρ * X)).coeff n)))
      exact ⟨n, by rw [hg, he, w639332]⟩

theorem w568719 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c)
    (ρ s t : PadicAlgCl p) :
    H.v 0 ρ (algebraMap (PadicAlgCl p) F s) ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ↔
      ‖s‖ ≤ ‖t‖ := by
  by_cases hs : s = 0
  · simp [hs]
  by_cases ht : t = 0
  · simp [ht, hs]
  have hs' : algebraMap (PadicAlgCl p) F s ≠ 0 := by simpa using hs
  have ht' : algebraMap (PadicAlgCl p) F t ≠ 0 := by simpa using ht
  rw [w901195 ((Valuation.ne_zero_iff _).2 hs') ((Valuation.ne_zero_iff _).2 ht')
    (H.real _ _ _) (H.real _ _ _), H.norm, H.norm]
  exact Real.log_le_log_iff (norm_pos_iff.2 hs) (norm_pos_iff.2 ht)

theorem w880151 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c)
    (ρ : PadicAlgCl p) (hρ : w668408 c 0 ρ) (P0 w828684 P Q : (PadicAlgCl p)[X]) (k k' : ℕ)
    (hP0 : w845359 P0 ‖ρ‖ k) (w307765 : w845359 w828684 ‖ρ‖ k') (hP : aeval z P ≠ 0)
    (hQ : aeval z Q ≠ 0)
    (w337904 : H.v 0 ρ (aeval z P * aeval z w828684 / (aeval z Q * aeval z P0) - 1) < 1)
    (τ : PadicAlgCl p) (hτ : (((k : ℤ) - k' : ℤ) : PadicAlgCl p) ≠ τ) :
    aeval z (X * derivative P * Q - X * derivative Q * P) / (aeval z P * aeval z Q) -
        algebraMap (PadicAlgCl p) F τ ≠ 0 ∧
      Real.log ‖(((k : ℤ) - k' : ℤ) : PadicAlgCl p) - τ‖ ≤
        w553964 (H.v 0 ρ (aeval z (X * derivative P * Q - X * derivative Q * P) /
          (aeval z P * aeval z Q) - algebraMap (PadicAlgCl p) F τ)) := by
  have hr : 0 < ‖ρ‖ := norm_pos_iff.2 hρ.2.1
  have w150308 : aeval z w828684 ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_div, zero_sub, Valuation.map_neg, Valuation.map_one] at w337904
    exact lt_irrefl _ w337904
  have w606977 : aeval z P0 ≠ 0 := by
    intro h
    rw [h, mul_zero, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at w337904
    exact lt_irrefl _ w337904
  have hlt : H.v 0 ρ (aeval z (P * w828684 - P0 * Q)) < H.v 0 ρ (aeval z (P0 * Q)) := by
    have e : aeval z P * aeval z w828684 / (aeval z Q * aeval z P0) - 1 =
        aeval z (P * w828684 - P0 * Q) / aeval z (P0 * Q) := by
      simp only [map_sub, map_mul]
      field_simp
    rw [e, Valuation.map_div] at w337904
    have hpos : 0 < H.v 0 ρ (aeval z (P0 * Q)) := by
      rw [Valuation.pos_iff, map_mul]
      exact mul_ne_zero w606977 hQ
    exact (div_lt_one₀ hpos).1 w337904
  have w491196 : ∃ j, ∀ n, ‖(P * w828684 - P0 * Q).coeff n‖ * ‖ρ‖ ^ n <
      ‖(P0 * Q).coeff j‖ * ‖ρ‖ ^ j := by
    obtain ⟨j, hj⟩ := (w277448 H ρ hρ (P0 * Q)).2
    refine ⟨j, fun n => ?_⟩
    have h2 := lt_of_le_of_lt ((w277448 H ρ hρ (P * w828684 - P0 * Q)).1 n) (hj ▸ hlt)
    have h3 := not_le.2 h2
    rw [w568719] at h3
    have h4 := not_le.1 h3
    simpa only [norm_mul, norm_pow] using h4
  obtain ⟨kl, w844255, hLP, w862032, w058584⟩ := w273973 P0 w828684 P Q ‖ρ‖ hr k k' hP0 w307765 w491196
  obtain ⟨n, hn⟩ := w853283 P Q ‖ρ‖ hr kl w844255 hLP w862032 τ
  have w256465 : (kl : PadicAlgCl p) - (w844255 : PadicAlgCl p) - τ =
      (((k : ℤ) - k' : ℤ) : PadicAlgCl p) - τ := by
    rw [← w058584]
    push_cast
    ring
  rw [w256465] at hn
  obtain ⟨t, ht⟩ : ∃ t, t = (((k : ℤ) - k' : ℤ) : PadicAlgCl p) - τ := ⟨_, rfl⟩
  rw [← ht] at hn ⊢
  have w846707 : t ≠ 0 := by rw [ht]; exact sub_ne_zero.2 hτ
  obtain ⟨N, hN⟩ : ∃ N : (PadicAlgCl p)[X],
      N = X * derivative P * Q - X * derivative Q * P - C τ * P * Q := ⟨_, rfl⟩
  rw [← hN] at hn
  have hE : aeval z (X * derivative P * Q - X * derivative Q * P) / (aeval z P * aeval z Q) -
      algebraMap (PadicAlgCl p) F τ = aeval z N / (aeval z P * aeval z Q) := by
    rw [hN]
    simp only [map_sub, map_mul, aeval_C]
    field_simp
  rw [hE]
  have w940719 : H.v 0 ρ (aeval z P) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff kl * ρ ^ kl)) := by
    obtain ⟨m, hm⟩ := (w277448 H ρ hρ P).2
    rw [hm, w568719, norm_mul, norm_mul, norm_pow, norm_pow]
    exact hLP.2.1 m
  have w734758 : H.v 0 ρ (aeval z Q) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (Q.coeff w844255 * ρ ^ w844255)) := by
    obtain ⟨m, hm⟩ := (w277448 H ρ hρ Q).2
    rw [hm, w568719, norm_mul, norm_mul, norm_pow, norm_pow]
    exact w862032.2.1 m
  have w974297 : H.v 0 ρ (algebraMap (PadicAlgCl p) F
      (t * (P.coeff kl * ρ ^ kl) * (Q.coeff w844255 * ρ ^ w844255))) ≤ H.v 0 ρ (aeval z N) := by
    refine le_trans ?_ ((w277448 H ρ hρ N).1 n)
    rw [w568719]
    simp only [norm_mul, norm_pow]
    exact hn
  have hpq : 0 < H.v 0 ρ (aeval z P * aeval z Q) := (Valuation.pos_iff _).2 (mul_ne_zero hP hQ)
  have hle : H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≤
      H.v 0 ρ (aeval z N / (aeval z P * aeval z Q)) := by
    rw [Valuation.map_div, le_div_iff₀ hpq]
    calc H.v 0 ρ (algebraMap (PadicAlgCl p) F t) * H.v 0 ρ (aeval z P * aeval z Q)
        = H.v 0 ρ (algebraMap (PadicAlgCl p) F t) *
          (H.v 0 ρ (aeval z P) * H.v 0 ρ (aeval z Q)) := by rw [Valuation.map_mul]
      _ ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F t) *
          (H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff kl * ρ ^ kl)) *
            H.v 0 ρ (algebraMap (PadicAlgCl p) F (Q.coeff w844255 * ρ ^ w844255))) :=
        mul_le_mul' le_rfl (mul_le_mul' w940719 w734758)
      _ = H.v 0 ρ (algebraMap (PadicAlgCl p) F
          (t * (P.coeff kl * ρ ^ kl) * (Q.coeff w844255 * ρ ^ w844255))) := by
        rw [map_mul (algebraMap (PadicAlgCl p) F) (t * _), map_mul (algebraMap (PadicAlgCl p) F) t,
          Valuation.map_mul, Valuation.map_mul, mul_assoc]
      _ ≤ H.v 0 ρ (aeval z N) := w974297
  have w713276 : H.v 0 ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (by simpa using w846707)
  have w701250 : aeval z N / (aeval z P * aeval z Q) ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hle
    exact w713276 (le_antisymm hle zero_le)
  refine ⟨w701250, ?_⟩
  rw [← H.norm 0 ρ t]
  exact (w901195 w713276 ((Valuation.ne_zero_iff _).2 w701250) (H.real _ _ _)
    (H.real _ _ _)).1 hle

theorem w804385 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c)
    (a ρ s t : PadicAlgCl p) (h : ‖s‖ ≤ ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) ≤ H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact zero_le'
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact hs (norm_le_zero_iff.mp h)
  rw [w901195 ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hs))
    ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ht)) (H.real _ _ _) (H.real _ _ _),
    H.norm, H.norm]
  exact Real.log_le_log (norm_pos_iff.2 hs) h

theorem w149671 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c)
    (a ρ s t : PadicAlgCl p) (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact absurd h (not_lt.2 (norm_nonneg _))
  have hvt := (Valuation.ne_zero_iff (H.v a ρ)).2 ((_root_.map_ne_zero (algebraMap _ F)).2 ht)
  refine lt_of_not_ge fun h' => ?_
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero] at h'
    exact hvt (le_antisymm h' zero_le')
  rw [w901195 hvt ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hs)) (H.real _ _ _)
    (H.real _ _ _), H.norm, H.norm] at h'
  exact absurd ((Real.log_le_log_iff (norm_pos_iff.2 ht) (norm_pos_iff.2 hs)).1 h') (not_le.2 h)


theorem w029687 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c)
    (w269957 : PadicAlgCl p) (w336326 : w269957 ≠ 0)
    (hst : ∀ a ρ, w668408 c a ρ → H.v a ρ (D z / (algebraMap (PadicAlgCl p) F w269957 * z) - 1) < 1)
    (ρ : PadicAlgCl p) (hρ : w668408 c 0 ρ) (g : F) (hg : g ≠ 0) (P0 w828684 : (PadicAlgCl p)[X])
    (hs : H.v 0 ρ (g * aeval z w828684 / aeval z P0 - 1) < 1) (k k' : ℕ)
    (hP : w845359 P0 ‖ρ‖ k) (hQ : w845359 w828684 ‖ρ‖ k') (τ : PadicAlgCl p)
    (hτ : ‖(((k : ℤ) - k' : ℤ) : PadicAlgCl p)‖ ≠ ‖τ‖) :
    D g / g - algebraMap (PadicAlgCl p) F (w269957 * τ) ≠ 0 ∧
      Real.log (‖w269957‖ * max ‖(((k : ℤ) - k' : ℤ) : PadicAlgCl p)‖ ‖τ‖) ≤
        w553964 (H.v 0 ρ (D g / g - algebraMap (PadicAlgCl p) F (w269957 * τ))) := by
  classical
  have hι : ∀ x : PadicAlgCl p, x ≠ 0 → algebraMap (PadicAlgCl p) F x ≠ 0 :=
    fun x hx => (_root_.map_ne_zero _).2 hx
  have w961853 : ∀ x : F, x ≠ 0 → H.v 0 ρ x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
  have hv1 : ∀ x : F, H.v 0 ρ x < 1 → H.v 0 ρ (1 + x) = 1 := fun x hx => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  obtain ⟨m, hm⟩ : ∃ m : PadicAlgCl p, m = (((k : ℤ) - k' : ℤ) : PadicAlgCl p) := ⟨_, rfl⟩
  rw [← hm] at hτ ⊢
  have hmt : ‖m - τ‖ = max ‖m‖ ‖τ‖ := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rwa [norm_neg]),
      norm_neg]
  have hμ : 0 < ‖m - τ‖ := by
    rw [hmt]
    rcases lt_or_gt_of_ne hτ with h | h
    · exact lt_max_of_lt_right ((norm_nonneg _).trans_lt h)
    · exact lt_max_of_lt_left ((norm_nonneg _).trans_lt h)
  have w071845 : m - τ ≠ 0 := norm_pos_iff.1 hμ
  have w401770 : ρ ≠ 0 := hρ.2.1
  have hzρ : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    have h1 := H.w290733 0 ρ hρ X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_one, map_zero,
      sub_zero, map_div₀, div_eq_one_iff_eq (w961853 _ (hι _ w401770))] at h1
    exact h1
  have w333658 : z ≠ 0 := fun h0 =>
    w961853 _ (hι _ w401770) (hzρ.symm.trans ((congrArg (H.v 0 ρ) h0).trans (map_zero _)))
  have w249735 := hι w269957 w336326
  obtain ⟨ε, hε⟩ : ∃ ε : F, ε = D z / (algebraMap (PadicAlgCl p) F w269957 * z) - 1 := ⟨_, rfl⟩
  have w316566 : H.v 0 ρ ε < 1 := hε ▸ hst 0 ρ hρ
  have hDz : D z = algebraMap (PadicAlgCl p) F w269957 * z * (1 + ε) := by
    rw [hε]
    field_simp
    ring
  have w019249 : H.v 0 ρ (D z) = H.v 0 ρ (algebraMap (PadicAlgCl p) F w269957) *
      H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    rw [hDz, map_mul, map_mul, hv1 ε w316566, mul_one, hzρ]
  have w767044 : H.v 0 ρ (g * aeval z w828684 / aeval z P0) = 1 := by
    have e : g * aeval z w828684 / aeval z P0 = 1 + (g * aeval z w828684 / aeval z P0 - 1) := by ring
    rw [e]
    exact hv1 _ hs
  have w395377 : aeval z P0 ≠ 0 := fun h0 => by
    rw [h0, div_zero, map_zero] at w767044
    exact zero_ne_one w767044
  have w704831 : aeval z w828684 ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_div, map_zero] at w767044
    exact zero_ne_one w767044
  obtain ⟨n, hn⟩ := (w277448 H ρ hρ P0).2
  obtain ⟨n', hn'⟩ := (w277448 H ρ hρ w828684).2
  obtain ⟨cg, hcg⟩ : ∃ cg : PadicAlgCl p, cg = (P0.coeff n * ρ ^ n) / (w828684.coeff n' * ρ ^ n') :=
    ⟨_, rfl⟩
  have w783857 : H.v 0 ρ g = H.v 0 ρ (algebraMap (PadicAlgCl p) F cg) := by
    rw [hcg, map_div₀, map_div₀ (H.v 0 ρ), ← hn, ← hn']
    rw [map_div₀, map_mul, div_eq_one_iff_eq (w961853 _ w395377)] at w767044
    rw [eq_div_iff (w961853 _ w704831), w767044]
  have hg0 : H.v 0 ρ g ≠ 0 := w961853 g hg
  have w234986 : cg ≠ 0 := fun h0 => hg0 (by rw [w783857, h0, map_zero, map_zero])
  obtain ⟨t0, w547048, w230550⟩ := NormedField.exists_norm_lt (PadicAlgCl p) (lt_min one_pos hμ)
  have w846707 : t0 ≠ 0 := norm_pos_iff.1 w547048
  have w991027 : H.v 0 ρ (algebraMap (PadicAlgCl p) F t0) < 1 := by
    have := w149671 H 0 ρ t0 1 (by rw [norm_one]; exact w230550.trans_le (min_le_left _ _))
    rwa [map_one, map_one] at this
  have w212866 : H.v 0 ρ (algebraMap (PadicAlgCl p) F t0) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) :=
    w149671 H 0 ρ _ _ (w230550.trans_le (min_le_right _ _))
  obtain ⟨P, Q, hPQ⟩ := H.dense 0 ρ hρ g (cg * t0) (mul_ne_zero w234986 w846707)
  rw [map_mul, map_mul, ← w783857] at hPQ
  obtain ⟨r, hr⟩ : ∃ r : F, r = aeval z P / aeval z Q := ⟨_, rfl⟩
  rw [← hr] at hPQ
  have hlt : H.v 0 ρ (g - r) < H.v 0 ρ g :=
    hPQ.trans (by simpa using mul_lt_mul_of_pos_left w991027 (zero_lt_iff.2 hg0))
  have w840286 : H.v 0 ρ r = H.v 0 ρ g := by
    have e : r = g - (g - r) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ hlt]
  have hr0 : r ≠ 0 := fun h0 => hg0 (by rw [← w840286, h0, map_zero])
  have hPz : aeval z P ≠ 0 := fun h0 => hr0 (by rw [hr, h0, zero_div])
  have hQz : aeval z Q ≠ 0 := fun h0 => hr0 (by rw [hr, h0, div_zero])
  obtain ⟨β, hβ⟩ : ∃ β : F, β = g / r - 1 := ⟨_, rfl⟩
  have w795875 : β * r = g - r := by
    rw [hβ]
    field_simp
  have w034343 : H.v 0 ρ β < H.v 0 ρ (algebraMap (PadicAlgCl p) F t0) := by
    rw [← w795875, map_mul, ← w840286, mul_comm (H.v 0 ρ r)] at hPQ
    exact lt_of_mul_lt_mul_right' hPQ
  have w195375 : H.v 0 ρ β < 1 := w034343.trans w991027
  have w116073 : H.v 0 ρ β < H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) := w034343.trans w212866
  have w036139 : H.v 0 ρ (1 + β) = 1 := hv1 β w195375
  have h1b : 1 + β = g / r := by
    rw [hβ]
    ring
  have w337904 : H.v 0 ρ (aeval z P * aeval z w828684 / (aeval z Q * aeval z P0) - 1) < 1 := by
    have e : aeval z P * aeval z w828684 / (aeval z Q * aeval z P0) - 1 =
        ((g * aeval z w828684 / aeval z P0 - 1) - β) / (1 + β) := by
      rw [h1b, hβ, hr]
      field_simp
      ring
    rw [e, map_div₀, w036139, div_one]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs w195375)
  have hτ' : m ≠ τ := fun h0 => hτ (by rw [h0])
  obtain ⟨w966046, w755456⟩ := w880151 H ρ hρ P0 w828684 P Q k k' hP hQ hPz hQz w337904 τ (hm ▸ hτ')
  rw [← hm] at w755456
  obtain ⟨w673928, w327966⟩ : ∃ w673928 : F, w673928 = aeval z (X * derivative P * Q - X * derivative Q * P) /
      (aeval z P * aeval z Q) := ⟨_, rfl⟩
  rw [← w327966] at w966046 w755456
  have hXm : H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) ≤
      H.v 0 ρ (w673928 - algebraMap (PadicAlgCl p) F τ) := by
    rw [w901195 (w961853 _ (hι _ w071845)) (w961853 _ w966046) (H.real _ _ _) (H.real _ _ _), H.norm]
    exact w755456
  have w770460 : H.v 0 ρ (algebraMap (PadicAlgCl p) F τ) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (m - τ)) :=
    w804385 H 0 ρ _ _ (by rw [hmt]; exact le_max_right _ _)
  have w477127 : H.v 0 ρ w673928 ≤ H.v 0 ρ (w673928 - algebraMap (PadicAlgCl p) F τ) := by
    calc H.v 0 ρ w673928 = H.v 0 ρ ((w673928 - algebraMap (PadicAlgCl p) F τ) +
          algebraMap (PadicAlgCl p) F τ) := by rw [sub_add_cancel]
      _ ≤ max (H.v 0 ρ (w673928 - algebraMap (PadicAlgCl p) F τ))
          (H.v 0 ρ (algebraMap (PadicAlgCl p) F τ)) := Valuation.map_add _ _ _
      _ ≤ _ := max_le le_rfl (w770460.trans hXm)
  have w378662 : D r / r = algebraMap (PadicAlgCl p) F w269957 * (1 + ε) * w673928 := by
    rw [hr, w327966, Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval, hDz]
    simp only [smul_eq_mul, map_sub, map_mul, aeval_X]
    field_simp
  have hg' : g = r * (1 + β) := by
    rw [h1b]
    field_simp
  have w902526 : (1 : F) + β ≠ 0 := fun h0 => by
    rw [h0, map_zero] at w036139
    exact zero_ne_one w036139
  have w105040 : D g / g = D r / r + D β / (1 + β) := by
    rw [hg', Derivation.leibniz, map_add, Derivation.map_one_eq_zero, zero_add, smul_eq_mul,
      smul_eq_mul]
    field_simp
    ring
  have hE : D g / g - algebraMap (PadicAlgCl p) F (w269957 * τ) =
      algebraMap (PadicAlgCl p) F w269957 * (w673928 - algebraMap (PadicAlgCl p) F τ) +
        (algebraMap (PadicAlgCl p) F w269957 * ε * w673928 + D β / (1 + β)) := by
    rw [w105040, w378662, map_mul]
    ring
  have w144291 : H.v 0 ρ (w673928 - algebraMap (PadicAlgCl p) F τ) ≠ 0 := w961853 _ w966046
  have w613610 : 0 < H.v 0 ρ (algebraMap (PadicAlgCl p) F w269957) := zero_lt_iff.2 (w961853 _ w249735)
  have hR1 : H.v 0 ρ (algebraMap (PadicAlgCl p) F w269957 * ε * w673928) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F w269957 * (w673928 - algebraMap (PadicAlgCl p) F τ)) := by
    rw [map_mul, map_mul, map_mul, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ w613610
    calc H.v 0 ρ ε * H.v 0 ρ w673928 ≤ H.v 0 ρ ε * H.v 0 ρ (w673928 - algebraMap (PadicAlgCl p) F τ) :=
          mul_le_mul_of_nonneg_left w477127 zero_le'
      _ < 1 * H.v 0 ρ (w673928 - algebraMap (PadicAlgCl p) F τ) :=
          mul_lt_mul_of_pos_right w316566 (zero_lt_iff.2 w144291)
      _ = _ := one_mul _
  have w043364 : H.v 0 ρ (D β / (1 + β)) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F w269957 * (w673928 - algebraMap (PadicAlgCl p) F τ)) := by
    rw [map_div₀, w036139, div_one, map_mul]
    have hlip := H.w994276 0 ρ hρ β
    rw [map_mul, w019249] at hlip
    have w079759 : 0 < H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := zero_lt_iff.2 (w961853 _ (hι _ w401770))
    refine lt_of_mul_lt_mul_right' (a := H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ)) ?_
    refine lt_of_le_of_lt hlip ?_
    rw [← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ w079759
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left (w116073.trans_le hXm) w613610
  have hR : H.v 0 ρ (algebraMap (PadicAlgCl p) F w269957 * ε * w673928 + D β / (1 + β)) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F w269957 * (w673928 - algebraMap (PadicAlgCl p) F τ)) :=
    lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hR1 w043364)
  have w357609 : H.v 0 ρ (D g / g - algebraMap (PadicAlgCl p) F (w269957 * τ)) =
      H.v 0 ρ (algebraMap (PadicAlgCl p) F w269957 * (w673928 - algebraMap (PadicAlgCl p) F τ)) := by
    rw [hE, Valuation.map_add_eq_of_lt_left _ hR]
  have w076856 : D g / g - algebraMap (PadicAlgCl p) F (w269957 * τ) ≠ 0 := fun h0 => by
    rw [h0, map_zero, map_mul] at w357609
    exact mul_ne_zero (w961853 _ w249735) w144291 w357609.symm
  refine ⟨w076856, ?_⟩
  have hfin : H.v 0 ρ (algebraMap (PadicAlgCl p) F (w269957 * (m - τ))) ≤
      H.v 0 ρ (D g / g - algebraMap (PadicAlgCl p) F (w269957 * τ)) := by
    rw [w357609, map_mul, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_left hXm zero_le'
  rw [w901195 (w961853 _ (hι _ (mul_ne_zero w336326 w071845))) (w961853 _ w076856) (H.real _ _ _)
    (H.real _ _ _), H.norm, norm_mul, hmt] at hfin
  exact hfin

theorem w700572 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  simp

theorem w549755 (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    t ^ q.den < (p : ℝ) ^ q.num ↔ Real.log t < q * Real.log p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (pow_pos ht _) (zpow_pos hp _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem w517167 (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    (p : ℝ) ^ q.num < t ^ q.den ↔ q * Real.log p < Real.log t := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (zpow_pos hp _) (pow_pos ht _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, div_lt_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem w752040 (p : ℕ) [Fact p.Prime] (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    ∃ ρ : PadicAlgCl p, x < ‖ρ‖ ∧ ‖ρ‖ < y := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have w159769 : 0 < Real.log p := Real.log_pos hp1
  have hy : 0 < y := hx.trans hxy
  obtain ⟨q, w094685, w423175⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right w159769).2 (Real.log_lt_log hx hxy))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (((p : PadicAlgCl p)⁻¹) ^ q.num) q.den_pos
  have hnorm : ‖ρ‖ ^ q.den = (p : ℝ) ^ q.num := by
    rw [← norm_pow, hρ, norm_zpow, norm_inv, w700572, inv_inv]
  refine ⟨ρ, lt_of_pow_lt_pow_left₀ q.den (norm_nonneg _) ?_,
    lt_of_pow_lt_pow_left₀ q.den hy.le ?_⟩
  · rw [hnorm, w549755 p q x hx]
    exact (div_lt_iff₀ w159769).1 w094685
  · rw [hnorm, w517167 p q y hy]
    exact (lt_div_iff₀ w159769).1 w423175

theorem w380122 (x r s : ℝ) (hs : s ≠ 0) (n : ℕ) :
    x * r ^ n = x * s ^ n * (r / s) ^ n := by
  rw [div_pow]
  field_simp

theorem w309717 {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (hP : P ≠ 0) (s : ℝ)
    (hs : 0 < s) : ∃ ε : ℝ, 0 < ε ∧ ε < s ∧ ∃ k k₂ : ℕ,
      (∀ r, s < r → r < s + ε → w845359 P r k) ∧
      (∀ r, s - ε < r → r < s → w845359 P r k₂) := by
  classical
  set f : ℕ → ℝ → ℝ := fun n r => ‖P.coeff n‖ * r ^ n with hf
  have w713276 : P.support.Nonempty := Polynomial.nonempty_support_iff.mpr hP
  set M := P.support.sup' w713276 (fun n => f n s) with hM
  set w892880 := P.support.filter (fun n => f n s = M) with w006910
  have w602169 : w892880.Nonempty := by
    obtain ⟨n, hn, w715728⟩ := Finset.exists_mem_eq_sup' w713276 (fun n => f n s)
    exact ⟨n, Finset.mem_filter.mpr ⟨hn, w715728.symm⟩⟩
  set k := w892880.max' w602169 with w082246
  set k₂ := w892880.min' w602169 with w249520
  have w255208 : k ∈ w892880 := Finset.max'_mem _ _
  have w548432 : k₂ ∈ w892880 := Finset.min'_mem _ _
  have w302204 : k ∈ P.support := (Finset.mem_filter.mp w255208).1
  have w147011 : k₂ ∈ P.support := (Finset.mem_filter.mp w548432).1
  have w433931 : f k s = M := (Finset.mem_filter.mp w255208).2
  have w628158 : f k₂ s = M := (Finset.mem_filter.mp w548432).2
  have hle : ∀ n ∈ P.support, f n s ≤ M := fun n hn => Finset.le_sup' (fun n => f n s) hn
  have hpos : ∀ n ∈ P.support, ∀ r : ℝ, 0 < r → 0 < f n r := by
    intro n hn r hr
    have hc : P.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
    exact mul_pos (norm_pos_iff.mpr hc) (pow_pos hr n)
  have w579418 : ∀ n, n ∉ P.support → ∀ r, f n r = 0 := by
    intro n hn r
    simp [hf, Polynomial.notMem_support_iff.mp hn]
  have w931902 : 0 < M := w433931 ▸ hpos k w302204 s hs
  have hcont : ∀ n, Continuous (f n) := fun n => continuous_const.mul (continuous_pow n)
  have w000881 : ∀ᶠ r in nhds s, ∀ n ∈ P.support.filter (fun n => f n s < M),
      f n r < f k r ∧ f n r < f k₂ r := by
    rw [Filter.eventually_all_finset]
    intro n hn
    have hlt : f n s < M := (Finset.mem_filter.mp hn).2
    exact ((hcont n).continuousAt.eventually_lt (hcont k).continuousAt (by rw [w433931]; exact hlt)).and
      ((hcont n).continuousAt.eventually_lt (hcont k₂).continuousAt (by rw [w628158]; exact hlt))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp w000881
  have hs0 : s ≠ 0 := hs.ne'
  refine ⟨min δ (s / 2), lt_min hδ (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith),
    k, k₂, ?_, ?_⟩
  · intro r hr1 w367731 n hnk
    show f n r < f k r
    have hr0 : 0 < r := by linarith
    have hdist : dist r s < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left δ (s / 2)]
    by_cases hn : n ∈ P.support
    · by_cases w715728 : f n s = M
      · have w190087 : n < k := lt_of_le_of_ne
          (Finset.le_max' w892880 n (Finset.mem_filter.mpr ⟨hn, w715728⟩)) hnk
        have h1 : 1 < r / s := (one_lt_div hs).mpr hr1
        have e1 := w380122 ‖P.coeff n‖ r s hs0 n
        have e2 := w380122 ‖P.coeff k‖ r s hs0 k
        change f n r = f n s * (r / s) ^ n at e1
        change f k r = f k s * (r / s) ^ k at e2
        rw [e1, e2, w715728, w433931]
        exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ h1 w190087) w931902
      · have hlt : f n s < M := lt_of_le_of_ne (hle n hn) w715728
        exact (hball hdist n (Finset.mem_filter.mpr ⟨hn, hlt⟩)).1
    · rw [w579418 n hn r]
      exact hpos k w302204 r hr0
  · intro r hr1 w367731 n hnk
    show f n r < f k₂ r
    have hr0 : 0 < r := by linarith [min_le_right δ (s / 2)]
    have hdist : dist r s < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left δ (s / 2)]
    by_cases hn : n ∈ P.support
    · by_cases w715728 : f n s = M
      · have w190087 : k₂ < n := lt_of_le_of_ne
          (Finset.min'_le w892880 n (Finset.mem_filter.mpr ⟨hn, w715728⟩)) (Ne.symm hnk)
        have h0 : 0 < r / s := div_pos hr0 hs
        have h1 : r / s < 1 := (div_lt_one hs).mpr w367731
        have e1 := w380122 ‖P.coeff n‖ r s hs0 n
        have e2 := w380122 ‖P.coeff k₂‖ r s hs0 k₂
        change f n r = f n s * (r / s) ^ n at e1
        change f k₂ r = f k₂ s * (r / s) ^ k₂ at e2
        rw [e1, e2, w715728, w628158]
        exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ h0 h1 w190087) w931902
      · have hlt : f n s < M := lt_of_le_of_ne (hle n hn) w715728
        exact (hball hdist n (Finset.mem_filter.mpr ⟨hn, hlt⟩)).2
    · rw [w579418 n hn r]
      exact hpos k₂ w147011 r hr0

theorem w635976 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : w553964 (γ * δ) = w553964 γ + w553964 δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  rw [← WithZero.coe_mul]
  simp only [w553964, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem w637924 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (z g : F) (P0 w828684 : (PadicAlgCl p)[X])
    (hs : v (g * aeval z w828684 / aeval z P0 - 1) < 1) : aeval z P0 ≠ 0 ∧ aeval z w828684 ≠ 0 := by
  constructor
  · intro h
    rw [h, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at hs
    exact lt_irrefl _ hs
  · intro h
    rw [h, mul_zero, zero_div, zero_sub, Valuation.map_neg, Valuation.map_one] at hs
    exact lt_irrefl _ hs

theorem w103843 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c)
    (ρ : PadicAlgCl p) (hρ : w668408 c 0 ρ) (P : (PadicAlgCl p)[X]) (k : ℕ)
    (hP : w845359 P ‖ρ‖ k) :
    aeval z P ≠ 0 ∧ w553964 (H.v 0 ρ (aeval z P)) = Real.log ‖P.coeff k‖ + k * Real.log ‖ρ‖ := by
  have w401770 : ρ ≠ 0 := hρ.2.1
  have hk : P.coeff k ≠ 0 := by
    intro h0
    have h1 := hP (k + 1) (by omega)
    rw [h0, norm_zero, zero_mul] at h1
    exact (not_lt.2 (by positivity)) h1
  have hak : P.coeff k * ρ ^ k ≠ 0 := mul_ne_zero hk (pow_ne_zero _ w401770)
  obtain ⟨hle, n, hn⟩ := w277448 H ρ hρ P
  have w182117 : H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff k * ρ ^ k)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hak)
  have hnk : n = k := by
    by_contra w713276
    have h1 := hle k
    rw [hn] at h1
    have han : P.coeff n * ρ ^ n ≠ 0 := by
      intro h0
      rw [h0, map_zero, Valuation.map_zero] at h1
      exact w182117 (le_antisymm h1 zero_le')
    have w865778 : H.v 0 ρ (algebraMap (PadicAlgCl p) F (P.coeff n * ρ ^ n)) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 han)
    rw [w901195 w182117 w865778 (H.real _ _ _) (H.real _ _ _), H.norm, H.norm,
      Real.log_le_log_iff (norm_pos_iff.2 hak) (norm_pos_iff.2 han), norm_mul, norm_mul,
      norm_pow, norm_pow] at h1
    exact absurd (hP n w713276) (not_lt.2 h1)
  subst hnk
  refine ⟨fun h0 => w182117 (by rw [← hn, h0, Valuation.map_zero]), ?_⟩
  rw [hn, H.norm, norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.2 hk)
    (pow_ne_zero _ (norm_ne_zero_iff.2 w401770)), Real.log_pow]

theorem w660782 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c)
    (ρ : PadicAlgCl p) (hρ : w668408 c 0 ρ) (g : F) (P0 w828684 : (PadicAlgCl p)[X])
    (hs : H.v 0 ρ (g * aeval z w828684 / aeval z P0 - 1) < 1) (k k' : ℕ)
    (hP : w845359 P0 ‖ρ‖ k) (hQ : w845359 w828684 ‖ρ‖ k') :
    w553964 (H.v 0 ρ g) = Real.log ‖P0.coeff k‖ - Real.log ‖w828684.coeff k'‖ +
      ((k : ℝ) - k') * Real.log ‖ρ‖ := by
  obtain ⟨hP0, hPl⟩ := w103843 H ρ hρ P0 k hP
  obtain ⟨w307765, hQl⟩ := w103843 H ρ hρ w828684 k' hQ
  have h1 : H.v 0 ρ (g * aeval z w828684 / aeval z P0) = 1 := by
    have h2 := Valuation.map_eq_of_sub_lt (H.v 0 ρ) (x := 1)
      (y := g * aeval z w828684 / aeval z P0) (by rw [Valuation.map_one]; exact hs)
    rwa [Valuation.map_one] at h2
  have w940719 : H.v 0 ρ (aeval z P0) ≠ 0 := (Valuation.ne_zero_iff _).2 hP0
  have w734758 : H.v 0 ρ (aeval z w828684) ≠ 0 := (Valuation.ne_zero_iff _).2 w307765
  rw [map_div₀, map_mul, div_eq_one_iff_eq w940719] at h1
  have w173606 : H.v 0 ρ g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact w940719 h1.symm
  have h3 := congrArg w553964 h1
  rw [w635976 w173606 w734758] at h3
  rw [hPl] at h3
  rw [hQl] at h3
  linarith

theorem w186409 {p : ℕ} [Fact p.Prime] (c : PadicAlgCl p) (hc1 : ‖c‖ < 1) (b : Bool)
    (hb : b = false → c ≠ 0) (P0 w828684 : (PadicAlgCl p)[X]) (hP : P0 ≠ 0) (hQ : w828684 ≠ 0) :
    ∃ k k' : ℕ, ∀ θ : ℝ, θ < 1 → ∃ ρ : PadicAlgCl p, w668408 c 0 ρ ∧
      θ < ‖if b then ρ else c / ρ‖ ∧ ‖if b then ρ else c / ρ‖ < 1 ∧
      w845359 P0 ‖ρ‖ k ∧ w845359 w828684 ‖ρ‖ k' := by
  cases b
  · have hc : c ≠ 0 := hb rfl
    have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
    obtain ⟨w873955, he1, -, w456038, -, w578897, -⟩ := w309717 P0 hP ‖c‖ hc0
    obtain ⟨w636152, w441559, -, w475049, -, w053627, -⟩ := w309717 w828684 hQ ‖c‖ hc0
    refine ⟨w456038, w475049, fun θ hθ => ?_⟩
    have w131870 : (0 : ℝ) < max θ (1 / 2) := lt_max_of_lt_right (by norm_num)
    have w884076 : max θ (1 / 2) < 1 := max_lt hθ (by norm_num)
    have w703197 : ‖c‖ < ‖c‖ / max θ (1 / 2) := by
      rw [lt_div_iff₀ w131870]
      nlinarith
    have hy : ‖c‖ < min (min (‖c‖ + w873955) (‖c‖ + w636152)) (min 1 (‖c‖ / max θ (1 / 2))) :=
      lt_min (lt_min (by linarith) (by linarith)) (lt_min hc1 w703197)
    obtain ⟨ρ, h1, h2⟩ := w752040 p ‖c‖ _ hc0 hy
    simp only [lt_min_iff] at h2
    obtain ⟨⟨ha, hb'⟩, w860464, w549761⟩ := h2
    have w401770 : 0 < ‖ρ‖ := hc0.trans h1
    refine ⟨ρ, ⟨Or.inr rfl, norm_pos_iff.1 w401770, w860464, ?_⟩, ?_, ?_, w578897 _ h1 ha, w053627 _ h1 hb'⟩
    · rw [norm_zero, max_eq_right (norm_nonneg _)]
      exact h1
    · simp only [Bool.false_eq_true, if_false, norm_div]
      rw [lt_div_iff₀ w401770]
      rw [lt_div_iff₀ w131870] at w549761
      nlinarith [le_max_left θ (1 / 2)]
    · simp only [Bool.false_eq_true, if_false, norm_div]
      rw [div_lt_one w401770]
      exact h1
  · obtain ⟨w873955, he1, w689903, -, w456038, -, w578897⟩ := w309717 P0 hP 1 one_pos
    obtain ⟨w636152, w441559, w855628, -, w475049, -, w053627⟩ := w309717 w828684 hQ 1 one_pos
    refine ⟨w456038, w475049, fun θ hθ => ?_⟩
    have hx0 : (0 : ℝ) < max (max θ ‖c‖) (max (1 - w873955) (1 - w636152)) :=
      lt_max_of_lt_right (lt_max_of_lt_left (by linarith))
    have hx1 : max (max θ ‖c‖) (max (1 - w873955) (1 - w636152)) < 1 :=
      max_lt (max_lt hθ hc1) (max_lt (by linarith) (by linarith))
    obtain ⟨ρ, h1, h2⟩ := w752040 p _ 1 hx0 hx1
    rw [max_lt_iff, max_lt_iff, max_lt_iff] at h1
    obtain ⟨⟨w002545, w549761⟩, ha, hb'⟩ := h1
    have w401770 : 0 < ‖ρ‖ := (norm_nonneg c).trans_lt w549761
    refine ⟨ρ, ⟨Or.inr rfl, norm_pos_iff.1 w401770, h2, ?_⟩, ?_, ?_,
      w578897 _ (by linarith) h2, w053627 _ (by linarith) h2⟩
    · rw [norm_zero, max_eq_right (norm_nonneg _)]
      exact w549761
    · simpa using w002545
    · simpa using h2

theorem w023649 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : w289150 l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (g : F) (hg : g ≠ 0) (P0 w828684 : (PadicAlgCl p)[X])
    (hs : ∀ ρ, w668408 c 0 ρ → H.v 0 ρ (g * aeval z w828684 / aeval z P0 - 1) < 1) (x : F)
    (q : ℤ → Prop) (L : ℤ → ℝ)
    (hL : ∀ ρ, w668408 c 0 ρ → ∀ k k' : ℕ, w845359 P0 ‖ρ‖ k → w845359 w828684 ‖ρ‖ k' →
      q ((k : ℤ) - k') → x ≠ 0 ∧ L ((k : ℤ) - k') ≤ w553964 (H.v 0 ρ x))
    (hq : q (if b then w875373 (w g) else -w875373 (w g))) :
    x ≠ 0 ∧ L (if b then w875373 (w g) else -w875373 (w g)) ≤ w553964 (w x) := by
  classical
  have hc1 : ‖c‖ < 1 := H.thin
  obtain ⟨w873201, w401770⟩ : ∃ ρ : PadicAlgCl p, w668408 c 0 ρ := by
    obtain ⟨ρ, h1, h2⟩ := w752040 p (max ‖c‖ (1 / 2)) 1 (lt_max_of_lt_right (by norm_num))
      (max_lt hc1 (by norm_num))
    rw [max_lt_iff] at h1
    refine ⟨ρ, Or.inr rfl, norm_pos_iff.1 (by linarith [h1.2]), h2, ?_⟩
    rw [norm_zero, max_eq_right (norm_nonneg _)]
    exact h1.1
  obtain ⟨w541754, w940878⟩ := w637924 (H.v 0 w873201) z g P0 w828684 (hs w873201 w401770)
  have hP0 : P0 ≠ 0 := fun h => w541754 (by rw [h, map_zero])
  have w307765 : w828684 ≠ 0 := fun h => w940878 (by rw [h, map_zero])
  obtain ⟨k, k', w062432⟩ := w186409 c hc1 b hw.1 P0 w828684 hP0 w307765
  obtain ⟨r, hr1, w840286⟩ := hw.2 g hg
  obtain ⟨w288486, hA1, he1, w689903, hP1, w146387⟩ := w062432 r hr1
  obtain ⟨w468430, hA2, w441559, w855628, hP2, w376242⟩ := w062432 _ w689903
  have w979360 := w840286 w288486 hA1 he1
  have G2 := w840286 w468430 hA2 (he1.trans w441559)
  have L1 := w660782 H.tov930451 w288486 hA1 g P0 w828684 (hs w288486 hA1) k k' hP1 w146387
  have L2 := w660782 H.tov930451 w468430 hA2 g P0 w828684 (hs w468430 hA2) k k' hP2 w376242
  have w784412 : ((k : ℤ) - k') = (if b then w875373 (w g) else -w875373 (w g)) := by
    have hp1 : 0 < ‖w288486‖ := norm_pos_iff.2 hA1.2.1
    have hp2 : 0 < ‖w468430‖ := norm_pos_iff.2 hA2.2.1
    cases b
    · have hc : c ≠ 0 := hw.1 rfl
      simp only [Bool.false_eq_true, if_false, norm_div] at w979360 G2 w441559 ⊢
      rw [Real.log_div (norm_ne_zero_iff.2 hc) hp1.ne'] at w979360
      rw [Real.log_div (norm_ne_zero_iff.2 hc) hp2.ne'] at G2
      have hlt : ‖w468430‖ < ‖w288486‖ := by
        rwa [div_lt_div_iff_of_pos_left (norm_pos_iff.2 hc) hp1 hp2] at w441559
      have hl : Real.log ‖w468430‖ < Real.log ‖w288486‖ := Real.log_lt_log hp2 hlt
      have h0 : ((k : ℝ) - k' + w875373 (w g)) * (Real.log ‖w288486‖ - Real.log ‖w468430‖) = 0 := by
        linear_combination (w979360 - L1) - (G2 - L2)
      rcases mul_eq_zero.1 h0 with h | h
      · exact_mod_cast (by linarith : ((k : ℝ) - k') = -(w875373 (w g) : ℝ))
      · linarith
    · simp only [if_true] at w979360 G2 w441559 ⊢
      have hl : Real.log ‖w288486‖ < Real.log ‖w468430‖ := Real.log_lt_log hp1 w441559
      have h0 : ((k : ℝ) - k' - w875373 (w g)) * (Real.log ‖w288486‖ - Real.log ‖w468430‖) = 0 := by
        linear_combination (w979360 - L1) - (G2 - L2)
      rcases mul_eq_zero.1 h0 with h | h
      · exact_mod_cast (by linarith : ((k : ℝ) - k') = (w875373 (w g) : ℝ))
      · linarith
  have hq' : q ((k : ℤ) - k') := by rw [w784412]; exact hq
  have hx0 : x ≠ 0 := (hL w288486 hA1 k k' hP1 w146387 hq').1
  refine ⟨hx0, ?_⟩
  rw [← w784412]
  obtain ⟨w949345, w915630, w639462⟩ := hw.2 x hx0
  by_contra hlt
  push_neg at hlt
  set B : ℝ := (w875373 (w x) : ℝ) with hB
  set δ : ℝ := L ((k : ℤ) - k') - w553964 (w x) with hδ
  have w522544 : 0 < δ := by rw [hδ]; linarith
  have hB1 : 0 < |B| + 1 := by positivity
  have w354342 : Real.exp (-(δ / (|B| + 1))) < 1 :=
    Real.exp_lt_one_iff.2 (by rw [neg_lt_zero]; positivity)
  obtain ⟨ρ, hA, he, w681963, hP, hQ⟩ := w062432 (max w949345 (Real.exp (-(δ / (|B| + 1)))))
    (max_lt w915630 w354342)
  rw [max_lt_iff] at he
  have w022898 : 0 < ‖if b then ρ else c / ρ‖ := (Real.exp_pos _).trans he.2
  have w823810 : Real.log ‖if b then ρ else c / ρ‖ < 0 := Real.log_neg w022898 w681963
  have w502370 : -(δ / (|B| + 1)) < Real.log ‖if b then ρ else c / ρ‖ :=
    (Real.lt_log_iff_exp_lt w022898).2 he.2
  have w860779 := w639462 ρ hA he.1
  have w328808 := (hL ρ hA k k' hP hQ hq').2
  rw [w860779] at w328808
  have h1 : B * Real.log ‖if b then ρ else c / ρ‖ ≤
      |B| * (-Real.log ‖if b then ρ else c / ρ‖) := by
    rw [← abs_of_neg w823810, ← abs_mul]
    exact le_abs_self _
  have h2 : |B| * (-Real.log ‖if b then ρ else c / ρ‖) ≤ |B| * (δ / (|B| + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h3 : |B| * (δ / (|B| + 1)) < δ := by
    rw [mul_div_assoc', div_lt_iff₀ hB1]
    nlinarith [abs_nonneg B]
  have h4 : L ((k : ℤ) - k') ≤ w553964 (w x) + B * Real.log ‖if b then ρ else c / ρ‖ := by
    rw [hB]; exact w328808
  linarith

theorem w280423 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : w289150 l D z c) (b : Bool) (w : Valuation F Γ) (hw : H.Germ b w)
    (hc : ∀ t : PadicAlgCl p, w875373 (w (algebraMap (PadicAlgCl p) F t)) = 0) (t : PadicAlgCl p)
    (ht : t ≠ 0) : w553964 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  have w713276 : algebraMap (PadicAlgCl p) F t ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).2 ht
  obtain ⟨r, hr1, hρ⟩ := hw.2 _ w713276
  have w223238 : ‖c‖ < 1 := H.thin
  have key : ∃ ρ : PadicAlgCl p, w668408 c 0 ρ ∧ r < ‖if b then ρ else c / ρ‖ := by
    cases b with
    | true =>
      obtain ⟨ρ, h1, h2⟩ := w752040 p (max (max r ‖c‖) (1 / 2)) 1
        (lt_max_of_lt_right (by norm_num)) (max_lt (max_lt hr1 w223238) (by norm_num))
      have hh : (1 / 2 : ℝ) < ‖ρ‖ := lt_of_le_of_lt (le_max_right _ _) h1
      refine ⟨ρ, ⟨Or.inr rfl, ?_, h2, ?_⟩, ?_⟩
      · intro h0
        rw [h0, norm_zero] at hh
        linarith
      · rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h1
      · rw [if_pos rfl]
        exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h1
    | false =>
      have hc0 : c ≠ 0 := hw.1 rfl
      have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
      have w155656 : 0 < max r ‖c‖ := lt_of_lt_of_le hcpos (le_max_right _ _)
      have hm1 : max r ‖c‖ < 1 := max_lt hr1 w223238
      have hy : ‖c‖ < min 1 (‖c‖ / max r ‖c‖) :=
        lt_min w223238 (by rw [lt_div_iff₀ w155656]; nlinarith)
      obtain ⟨ρ, h1, h2⟩ := w752040 p ‖c‖ (min 1 (‖c‖ / max r ‖c‖)) hcpos hy
      have w083854 : 0 < ‖ρ‖ := hcpos.trans h1
      refine ⟨ρ, ⟨Or.inr rfl, norm_pos_iff.1 w083854, lt_of_lt_of_le h2 (min_le_left _ _), ?_⟩, ?_⟩
      · rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact h1
      · have h3 : ‖ρ‖ < ‖c‖ / max r ‖c‖ := lt_of_lt_of_le h2 (min_le_right _ _)
        rw [lt_div_iff₀ w155656] at h3
        rw [if_neg (by decide), norm_div, lt_div_iff₀ w083854]
        nlinarith [le_max_left r ‖c‖]
  obtain ⟨ρ, hA, hgt⟩ := key
  have h := hρ ρ hA hgt
  rw [H.norm, hc t] at h
  simp only [Int.cast_zero, zero_mul, add_zero] at h
  linarith

end w168223
theorem w168223 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : v420879 l D)
    (e : Σ x, (A.S x).Dir) (hc : A.c (A.w156992 e).1 ≠ 0) : v949032 (A.S e.1) e.2 := by
  classical
  obtain ⟨i, b, hib⟩ : ∃ i b, A.w156992 e = (i, b) := ⟨_, _, rfl⟩
  have hci : A.c i ≠ 0 := by rw [hib] at hc; exact hc
  have hW : (A.H i).Germ b ((A.S e.1).w e.2) := by
    have h := (A.germ e).1
    rw [hib] at h
    exact h
  obtain ⟨w269957, w336326, hst⟩ := A.w748480 i
  have hst' : ∀ a ρ, w668408 (A.c i) a ρ → (A.H i).v a ρ
      (D (A.z i) / (algebraMap (PadicAlgCl p) F w269957 * A.z i) - 1) < 1 := by
    intro a ρ h
    have h1 := hst a ρ h
    rwa [if_neg hci] at h1
  have hconst : ∀ t : PadicAlgCl p, t ≠ 0 →
      w553964 ((A.S e.1).w e.2 (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ :=
    fun t ht => w168223.w280423 (A.H i) b _ hW (fun t => (A.S e.1).const e.2 t) t ht
  have hbound : ∀ g : F, g ≠ 0 → ∀ τ : PadicAlgCl p,
      ‖((w875373 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ ≠ ‖τ‖ →
      D g / g - algebraMap (PadicAlgCl p) F (w269957 * τ) ≠ 0 ∧
      Real.log (‖w269957‖ * max ‖((w875373 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ ‖τ‖) ≤
        w553964 ((A.S e.1).w e.2 (D g / g - algebraMap (PadicAlgCl p) F (w269957 * τ))) := by
    intro g hg τ hτ
    obtain ⟨P0, w828684, hs, -⟩ := (A.H i).split g hg
    have hn : ‖(((if b then w875373 ((A.S e.1).w e.2 g) else -w875373 ((A.S e.1).w e.2 g)) : ℤ) :
        PadicAlgCl p)‖ = ‖((w875373 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ := by
      split_ifs <;> simp
    have key := w168223.w023649 (A.H i) b _ hW g hg P0 w828684 (fun ρ hρ => hs 0 ρ hρ)
      (D g / g - algebraMap (PadicAlgCl p) F (w269957 * τ))
      (fun n : ℤ => ‖(n : PadicAlgCl p)‖ ≠ ‖τ‖)
      (fun n : ℤ => Real.log (‖w269957‖ * max ‖(n : PadicAlgCl p)‖ ‖τ‖))
      (fun ρ hρ k k' hP hQ hq => w168223.w029687 (A.H i).tov930451 w269957 w336326 hst' ρ hρ g hg
        P0 w828684 (hs 0 ρ hρ) k k' hP hQ τ hq)
      (by rw [hn]; exact hτ)
    beta_reduce at key
    rw [hn] at key
    exact key
  refine ⟨w269957, w336326, fun g hg => ⟨?_, ?_⟩⟩
  · by_cases hm : w875373 ((A.S e.1).w e.2 g) = 0
    · rw [hm]
      simp
    have w895501 : ((w875373 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) ≠ 0 := Int.cast_ne_zero.2 hm
    have h0 : ‖((w875373 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ ≠ ‖(0 : PadicAlgCl p)‖ := by
      rw [norm_zero]
      exact norm_ne_zero_iff.2 w895501
    obtain ⟨w713276, hle⟩ := hbound g hg 0 h0
    simp only [mul_zero, map_zero, sub_zero, norm_zero] at w713276 hle
    have e1 : ((w875373 ((A.S e.1).w e.2 g) : ℤ) : F) * algebraMap (PadicAlgCl p) F w269957 =
        algebraMap (PadicAlgCl p) F (((w875373 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * w269957) := by
      rw [map_mul, map_intCast]
    have w062960 : ((w875373 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * w269957 ≠ 0 := mul_ne_zero w895501 w336326
    rw [e1, w168223.w498303 (A.S e.1) e.2
      ((_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).2 w062960) w713276, hconst _ w062960, norm_mul]
    rw [max_eq_left (norm_nonneg _)] at hle
    rwa [mul_comm]
  · intro κ hκ
    have hκ' : κ ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.map_zero] at hκ
      exact absurd hκ (not_lt.2 zero_le)
    have w306972 : algebraMap (PadicAlgCl p) F κ ≠ 0 := (_root_.map_ne_zero _).2 hκ'
    have w394062 : ‖((w875373 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p)‖ = ‖κ / w269957‖ := by
      by_contra w713276
      obtain ⟨hx, hle⟩ := hbound g hg (κ / w269957) w713276
      rw [mul_div_cancel₀ _ w336326] at hx hle
      have hle' : (A.S e.1).w579066 (algebraMap (PadicAlgCl p) F κ) ≤
          (A.S e.1).w579066 (D g / g - algebraMap (PadicAlgCl p) F κ) := by
        rw [w168223.w498303 (A.S e.1) e.2 w306972 hx, hconst κ hκ']
        refine le_trans ?_ hle
        apply Real.log_le_log (norm_pos_iff.2 hκ')
        have h2 : ‖κ‖ = ‖w269957‖ * ‖κ / w269957‖ := by
          rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 w336326)]
        rw [h2]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
      exact absurd hκ (not_lt.2 hle')
    have w895501 : ((w875373 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) ≠ 0 := by
      intro h
      rw [h, norm_zero, eq_comm, norm_eq_zero] at w394062
      exact div_ne_zero hκ' w336326 w394062
    have w062960 : ((w875373 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * w269957 ≠ 0 := mul_ne_zero w895501 w336326
    have hnorm : ‖((w875373 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * w269957‖ = ‖κ‖ := by
      rw [norm_mul, w394062, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 w336326)]
    have e1 : ((w875373 ((A.S e.1).w e.2 g) : ℤ) : F) * algebraMap (PadicAlgCl p) F w269957 =
        algebraMap (PadicAlgCl p) F (((w875373 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * w269957) := by
      rw [map_mul, map_intCast]
    have hm0 : algebraMap (PadicAlgCl p) F (((w875373 ((A.S e.1).w e.2 g) : ℤ) : PadicAlgCl p) * w269957)
        ≠ 0 := (_root_.map_ne_zero _).2 w062960
    rw [e1]
    apply le_antisymm
    · rw [w168223.w498303 (A.S e.1) e.2 hm0 w306972, hconst _ w062960, hconst _ hκ', hnorm]
    · rw [w168223.w498303 (A.S e.1) e.2 w306972 hm0, hconst _ w062960, hconst _ hκ', hnorm]

theorem w597535 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) : w875373 (x / y) = w875373 x - w875373 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_div]
  simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [toAdd_div]
  change -((Multiplicative.toAdd a).2 - (Multiplicative.toAdd b).2) =
    -(Multiplicative.toAdd a).2 - -(Multiplicative.toAdd b).2
  ring

theorem w237736 (x : Γ) (h0 : w553964 x = 0) (h1 : 1 < x) : w875373 x < 0 := by
  have hx : x ≠ 0 := by rintro rfl; exact absurd h1 (by simp)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h0
  simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one] at h1
  have h2 := Prod.Lex.lt_iff.mp h1
  change (Multiplicative.toAdd a).1 = 0 at h0
  change -(Multiplicative.toAdd a).2 < 0
  rcases h2 with h2 | ⟨_, h2⟩
  · exact absurd h2 (by change ¬ (0:ℝ) < (Multiplicative.toAdd a).1; rw [h0]; exact lt_irrefl 0)
  · change (0:ℤ) < (Multiplicative.toAdd a).2 at h2
    omega

theorem w423653 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : v420879 l D)
    (hF : v078632 D) (g h : F) (hD : D (g / h) ≠ 0) :
    ∃ i a, w231743 (A.c i) a ∧ 0 < w875373 ((A.H i).u a (g / h)) ∧
      (w875373 ((A.H i).u a g) ≠ 0 ∨ w875373 ((A.H i).u a h) ≠ 0) := by
  have hg : g ≠ 0 := by rintro rfl; simp at hD
  have hh : h ≠ 0 := by rintro rfl; simp at hD
  have hex : ∃ u, w877358 (PadicAlgCl p) u ∧ ¬ u (h / g) ≤ 1 := by
    by_contra hn
    push Not at hn
    obtain ⟨c, hc⟩ := hF.const (h / g) hn
    apply hD
    have hq : g / h = algebraMap (PadicAlgCl p) F c⁻¹ := by
      rw [map_inv₀, ← hc, inv_div]
    rw [hq, Derivation.map_algebraMap]
  obtain ⟨u, hu, hu1⟩ := hex
  have w088828 : w875373 (u (h / g)) ≠ 0 := (w237736 _ (hu.1 _) (not_le.mp hu1)).ne
  obtain ⟨i, a, ha, hiff⟩ := A.all u hu ⟨_, w088828⟩
  refine ⟨i, a, ha, ?_⟩
  have w573381 := ((A.H i).place a ha).1
  have hv1 : 1 < (A.H i).u a (h / g) := not_le.mp (fun hle => hu1 ((hiff _).mpr hle))
  have hneg := w237736 _ (w573381.1 _) hv1
  have hg0 : (A.H i).u a g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have w767044 : (A.H i).u a h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rw [map_div₀, w597535 _ _ w767044 hg0] at hneg
  rw [map_div₀, w597535 _ _ hg0 w767044]
  refine ⟨by omega, ?_⟩
  by_contra hc
  push Not at hc
  omega

theorem w944395 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : v420879 l D)
    (base : Set F) (hb : base.Finite) :
    {j | A.c j ≠ 0 ∨ ∃ a, w231743 (A.c j) a ∧ ∃ g ∈ base, w875373 ((A.H j).u a g) ≠ 0}.Finite := by
  classical
  have := A.finite
  have h1 : {j | A.c j ≠ 0}.Finite := by
    refine (Set.finite_range fun w698452 : A.V × Bool =>
      (A.w156992 ⟨w698452.1, (A.two w698452.1).choose w698452.2⟩).1).subset ?_
    intro j hj
    obtain ⟨e, he⟩ := A.w069986 j true (fun h => absurd h (by simp))
    obtain ⟨b, hb'⟩ := (A.two e.1).choose_spec e.2 (by
      rw [show (⟨e.1, e.2⟩ : Σ x, (A.S x).Dir) = e from rfl, he]; exact hj)
    refine ⟨(e.1, b), ?_⟩
    show (A.w156992 ⟨e.1, (A.two e.1).choose b⟩).1 = j
    rw [← hb']
    rw [show (⟨e.1, e.2⟩ : Σ x, (A.S x).Dir) = e from rfl, he]
  have h2 : (⋃ g ∈ base, {i | ∃ a, w231743 (A.c i) a ∧ w875373 ((A.H i).u a g) ≠ 0}).Finite :=
    hb.biUnion fun g _ => A.w312980 g
  refine (h1.union h2).subset ?_
  rintro j (hj | ⟨a, ha, g, hg, hga⟩)
  · exact Or.inl hj
  · exact Or.inr (Set.mem_biUnion hg ⟨a, ha, hga⟩)


end w526362

end w439130.w057554
