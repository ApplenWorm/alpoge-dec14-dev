import P.M60413

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554 Polynomial Equiv
open Classical

namespace w042869

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F)

theorem w253926 {x y : F} {A : Γ} (e : x = y) (h : w y ≤ A) : w x ≤ A := e ▸ h

theorem w534775 {x y : F} {A B : Γ} (hx : w x ≤ A) (hy : w y ≤ B) : w (x * y) ≤ A * B := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem w498201 {x y : F} (h2 : (2 : F) ≠ 0) (hx : w x ≤ w 2) (hy : w y ≤ w 2) :
    w (x * y / 2) ≤ w 2 := by
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 h2), map_mul]
  exact mul_le_mul' hx hy

theorem w972854 (hF : w702175 w δ q) {h : F} (hh : h ≠ 0) : w (q h / h ^ 2) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (pow_ne_zero 2 hh)), map_pow]
  exact hF.bound h

theorem w936615 (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b)) :
    w (δ 1) ≤ w 2 := by
  have := hmul 1 1
  simp only [mul_one, one_mul, map_one] at this
  exact w253926 w (by ring) ((Valuation.map_neg w _).trans_le this)

theorem w617146 (hF : w702175 w δ q) : w (q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2) ≤ w 2 := by
  have := hF.mul 1 1
  simp only [mul_one, one_mul, one_pow, map_one] at this
  exact this

theorem w031934 (h2 : (2 : F) ≠ 0)
    (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b))
    (hF : w702175 w δ q) {g h g' : F} (hg : g ≠ 0) (hh : h ≠ 0) (hg' : g' ≠ 0) :
    w (v489398 D δ q (g * g') h - v489398 D δ q g h - v489398 D δ q g' h) ≤
      w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2 := by
  set S := max (size D w δ g h) (size D w δ g' h) with hS
  have hs1 : max (w (w403562 D δ g h)) (max (w (v407895 D g)) (w (v407895 D h))) ≤ S := le_max_left _ _
  have w344415 : max (w (w403562 D δ g' h)) (max (w (v407895 D g')) (w (v407895 D h))) ≤ S := le_max_right _ _
  have w513829 : w (w403562 D δ g h) ≤ S := (le_max_left _ _).trans hs1
  have hJ' : w (w403562 D δ g' h) ≤ S := (le_max_left _ _).trans w344415
  have ha : w (v407895 D g) ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans hs1
  have ha' : w (v407895 D g') ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans w344415
  have hb : w (v407895 D h) ≤ S := ((le_max_right _ _).trans (le_max_right _ _)).trans hs1
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (δ (g * g') - g * δ g' - g' * δ g) / (g * g') := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (q (g * g') - g ^ 2 * q g' - g' ^ 2 * q g -
      ((δ (g * g') - g * δ g' - g' * δ g) / 2) ^ 2) / (g * g') ^ 2 := ⟨_, rfl⟩
  have key : v489398 D δ q (g * g') h - v489398 D δ q g h - v489398 D δ q g' h =
      2 * (w403562 D δ g h * w403562 D δ g' h) + ε * ε / 2 * (v407895 D h * v407895 D h) +
      ε * ((w403562 D δ g h + w403562 D δ g' h) * v407895 D h) + R * (v407895 D h * v407895 D h) +
      2 * (q h / h ^ 2 * (v407895 D g * v407895 D g')) := by
    subst hε hR
    simp only [v489398, w403562, symbol, v407895, Derivation.leibniz, smul_eq_mul]
    field_simp
    ring
  have w316566 : w ε ≤ w 2 := by
    rw [hε, map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero hg hg')), map_mul]
    exact hmul g g'
  have hR1 : w R ≤ w 2 := by
    rw [hR, map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (pow_ne_zero 2 (mul_ne_zero hg hg'))),
      map_pow, map_mul]
    exact hF.mul g g'
  rw [key, sq S]
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_) ?_
  · exact w534775 w le_rfl (w534775 w w513829 hJ')
  · exact w534775 w (w498201 w h2 w316566 w316566) (w534775 w hb hb)
  · exact w534775 w w316566 (w534775 w (w.map_add_le w513829 hJ') hb)
  · exact w534775 w hR1 (w534775 w hb hb)
  · simpa only [one_mul] using w534775 w le_rfl (w534775 w (w972854 w δ q hF hh) (w534775 w ha ha'))

theorem w714149 (h2 : (2 : F) ≠ 0)
    (w081924 : ∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b))
    (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b))
    (hF : w702175 w δ q) {h : F} (hh : h ≠ 0) :
    w (v489398 D δ q (-1) h - v407895 D h ^ 2) ≤ w 2 * w (v407895 D h) ^ 2 := by
  have w579870 : δ 0 = 0 := by
    have := w081924 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at this
    have h0 := (Valuation.zero_iff w).1 (le_antisymm this zero_le)
    linear_combination -h0
  have w190203 : q 0 = 0 := by
    have := hF.bound 0
    rw [map_zero, zero_pow two_ne_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have w110546 := w936615 w δ hmul
  have hdm : w (δ (-1)) ≤ w 2 := by
    have := w081924 1 (-1)
    simp only [add_neg_cancel, w579870, Valuation.map_neg, map_one, max_self, mul_one] at this
    exact w253926 w (by ring : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1)
      (w.map_sub_le ((Valuation.map_neg w _).trans_le this) w110546)
  have hA1 := hF.add 1 (-1)
  simp only [add_neg_cancel, w579870, w190203, Valuation.map_neg, map_one, max_self, one_pow, mul_one,
    one_mul] at hA1
  have hE : w ((δ (-1) / 2) ^ 2 + q (-1) - 1) ≤ w 2 :=
    w253926 w (by field_simp; ring : (δ (-1) / 2) ^ 2 + q (-1) - 1 =
      -(0 - q 1    - q (-1) - -1 - ((0 - δ 1 - δ (-1)) / 2) ^ 2) +
        (q 1 -     q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2) - δ 1 * δ (-1) / 2)
      (w.map_sub_le (w.map_add_le ((Valuation.map_neg w _).trans_le hA1) (w617146 w δ q hF))
        (w498201 w h2 w110546 hdm))
  have key : v489398 D δ q (-1) h - v407895 D h ^ 2 =
      ((δ (-1) / 2) ^ 2 + q (-1) - 1) * v407895 D h ^ 2 := by
    simp only [v489398, w403562, symbol, v407895, map_neg, Derivation.map_one_eq_zero, neg_zero]
    field_simp
    ring
  rw [key, map_mul, map_pow]
  exact mul_le_mul' hE le_rfl

theorem w499746 (hF : w702175 w δ q) {h : F} (hh : h ≠ 0) :
    w (v489398 D δ q h h - v407895 D h ^ 2) ≤ w 2 * w (v407895 D h) ^ 2 := by
  have key : v489398 D δ q h h - v407895 D h ^ 2 = 2 * (q h / h ^ 2) * v407895 D h ^ 2 := by
    simp only [v489398, w403562, symbol, v407895]
    field_simp
    ring
  rw [key, map_mul, map_mul, map_pow]
  exact mul_le_mul' (mul_le_of_le_one_right' (w972854 w δ q hF hh)) le_rfl

theorem w628837 (h2 : (2 : F) ≠ 0)
    (w081924 : ∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b))
    (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b))
    (hF : w702175 w δ q) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) (w420040 : w h ≤ 1)
    (hH : w (1 + h) = 1) :
    w ((1 + h) ^ 2 * v489398 D δ q g (1 + h) - h ^ 2 * v489398 D δ q g h -
      h * v407895 D g * (v407895 D h - v407895 D g)) ≤
      w 2 * max (w (w403562 D δ g (1 + h))) (w (v407895 D g)) * w (v407895 D g) := by
  have w152520 : (1 + h) ≠ 0 := by
    intro e; rw [e, map_zero] at hH; exact zero_ne_one hH
  have w110546 := w936615 w δ hmul
  have hmax : max (w 1) (w h) = 1 := by rw [map_one]; exact max_eq_left w420040
  have he : w (δ (1 + h) - δ 1 - δ h) ≤ w 2 := by
    have := w081924 1 h; rwa [hmax, mul_one] at this
  have hA := hF.add 1 h
  rw [hmax, one_pow, mul_one, one_mul] at hA
  obtain ⟨e, w878028⟩ : ∃ e, e = δ (1 + h) - δ 1 - δ h := ⟨_, rfl⟩
  obtain ⟨A, w880115⟩ : ∃ A, A = q (1 + h) - q 1 - q h - h - ((δ (1 + h) - δ 1 - δ h) / 2) ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨B, w575850⟩ : ∃ B, B = q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2 := ⟨_, rfl⟩
  have key : (1 + h) ^ 2 * v489398 D δ q g (1 + h) - h ^ 2 * v489398 D δ q g h -
      h * v407895 D g * (v407895 D h - v407895 D g) =
      -((1 + h) * w403562 D δ g (1 + h) * (δ 1 + e) * v407895 D g) +
        (A - B + 2 * h - δ 1 * (δ 1 + e) / 2) * v407895 D g ^ 2 := by
    subst w878028 w880115 w575850
    simp only [v489398, w403562, symbol, v407895, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have hde : w (δ 1 + e) ≤ w 2 := w.map_add_le w110546 (w878028 ▸ he)
  have h2h : w (2 * h) ≤ w 2 := by rw [map_mul]; exact mul_le_of_le_one_right' w420040
  have hc : w (A - B + 2 * h - δ 1 * (δ 1 + e) / 2) ≤ w 2 :=
    w.map_sub_le (w.map_add_le (w.map_sub_le (w880115 ▸ hA) (w575850 ▸ w617146 w δ q hF)) h2h)
      (w498201 w h2 w110546 hde)
  rw [key]
  refine w.map_add_le ((Valuation.map_neg w _).trans_le ?_) ?_
  · calc _ ≤ 1 * max (w (w403562 D δ g (1 + h))) (w (v407895 D g)) * w 2 * w (v407895 D g) :=
          w534775 w (w534775 w (w534775 w hH.le (le_max_left _ _)) hde) le_rfl
      _ = _ := by rw [one_mul, mul_comm (max _ _) (w 2)]
  · calc _ = w (A - B + 2 * h - δ 1 * (δ 1 + e) / 2) * (w (v407895 D g) * w (v407895 D g)) := by
          rw [map_mul, map_pow, sq]
      _ ≤ w 2 * (max (w (w403562 D δ g (1 + h))) (w (v407895 D g)) * w (v407895 D g)) :=
          mul_le_mul' hc (mul_le_mul' (le_max_right _ _) le_rfl)
      _ = _ := (mul_assoc _ _ _).symm

end w042869

theorem w042869 : v602443 := by
  intro K F _ _ _ _ _ D u _ w δ q _ hA hF g h g' hg hh hg'
  have w376289 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero (α := K))
    rwa [map_ofNat] at this
  have w081924 : ∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b) := fun a b => by
    have := hA.add a b; rwa [Nat.cast_ofNat] at this
  have hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b) := fun a b => by
    have := hA.mul a b; rwa [Nat.cast_ofNat] at this
  exact ⟨w042869.w031934 D w δ q w376289 hmul hF hg hh hg',
    w042869.w714149 D w δ q w376289 w081924 hmul hF hh, w042869.w499746 D w δ q hF hh,
    fun w420040 hH => w042869.w628837 D w δ q w376289 w081924 hmul hF hg hh w420040 hH⟩

end w439130.w559789
