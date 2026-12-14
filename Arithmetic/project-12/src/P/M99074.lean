import P.M60787

noncomputable section

namespace w439130.w376741

open Classical w439130.w469703 w439130.w057554 IntermediateField

namespace w175995

variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}

structure w632775 (w : Valuation F Γ) (δ : F → F) : Prop where
  add : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h)
  mul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h)
  prime : w (δ 2 - 2) ≤ w 2 * w 2

theorem w210664 (h : v090508 2 w δ) : w632775 w δ where
  add g k := by simpa using h.add g k
  mul g k := by simpa using h.mul g k
  prime := by simpa using h.prime

theorem v032146 (h : w632775 w δ) : δ 0 = 0 := by
  have h1 := h.add 0 0
  rw [add_zero, Valuation.map_zero, max_self, mul_zero,
    show δ 0 - δ 0 - δ 0 = -δ 0 by ring, Valuation.map_neg] at h1
  exact (Valuation.zero_iff w).1 (le_antisymm h1 zero_le)

theorem w286405 (h : w632775 w δ) : w (δ 1) ≤ w 2 := by
  have h1 := h.mul 1 1
  rw [mul_one, Valuation.map_one, mul_one, mul_one, one_mul,
    show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h1
  exact h1

theorem w796524 (h : w632775 w δ) : w (δ (-1)) ≤ w 2 := by
  have h1 := h.add 1 (-1)
  rw [Valuation.map_neg, Valuation.map_one, max_self, mul_one, add_neg_cancel, v032146 h] at h1
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact w.map_sub_le (by rw [Valuation.map_neg]; exact h1) (w286405 h)

theorem w160462 (h : w632775 w δ) (g k : F) :
    w (δ (g - k) - δ g + δ k) ≤ w 2 * max (w g) (w k) := by
  have h1 := h.add g (-k)
  have h2 := h.mul (-1) k
  rw [Valuation.map_neg] at h1
  rw [Valuation.map_neg, Valuation.map_one, one_mul, neg_one_mul] at h2
  have e : δ (g - k) - δ g + δ k = (δ (g + -k) - δ g - δ (-k)) +
      (δ (-k) - -1 * δ k - k * δ (-1)) + k * δ (-1) := by
    rw [← sub_eq_add_neg]; ring
  rw [e]
  refine w.map_add_le (w.map_add_le h1 (h2.trans ?_)) ?_
  · exact mul_le_mul' le_rfl (le_max_right _ _)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (w796524 h) (le_max_right _ _)

theorem v791119 (h : w632775 w δ) (X : F) :
    w (δ (X * (X + 2)) - 2 * (X + 1) * δ X - 2 * X) ≤ w 2 * (w X * max (w X) (w 2)) := by
  have e1 := h.add X 2
  have e0 := h.prime
  have e2 := h.mul X (X + 2)
  have e : δ (X * (X + 2)) - 2 * (X + 1) * δ X - 2 * X = (δ (X * (X + 2)) - X * δ (X + 2) -
      (X + 2) * δ X) + X * (δ (X + 2) - δ X - δ 2) + X * (δ 2 - 2) := by ring
  rw [e]
  refine w.map_add_le (w.map_add_le (e2.trans ?_) ?_) ?_
  · exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (w.map_add X 2))
  · rw [Valuation.map_mul]
    calc w X * w (δ (X + 2) - δ X - δ 2) ≤ w X * (w 2 * max (w X) (w 2)) :=
          mul_le_mul' le_rfl e1
      _ = w 2 * (w X * max (w X) (w 2)) := by rw [mul_left_comm]
  · rw [Valuation.map_mul]
    calc w X * w (δ 2 - 2) ≤ w X * (w 2 * max (w X) (w 2)) :=
          mul_le_mul' le_rfl (e0.trans (mul_le_mul' le_rfl (le_max_right _ _)))
      _ = w 2 * (w X * max (w X) (w 2)) := by rw [mul_left_comm]

theorem v537254 (h : w632775 w δ) (hc : w 2 ≤ 1) (x0 x1 w838305 w862646 : F) (M : Γ)
    (h0 : w x0 ≤ M) (h1 : w x1 ≤ M) (h2 : w w838305 ≤ M) (h3 : w w862646 ≤ M)
    (hr : x0 ^ 2 + w862646 ^ 2 = x1 ^ 2 + w838305 ^ 2) :
    w (2 * (x0 * δ x0 + w862646 * δ w862646 - x1 * δ x1 - w838305 * δ w838305) + (x0 + w862646 - x1 - w838305) ^ 2) ≤
      w 2 * w 2 * (M * M) := by
  obtain ⟨P, hP⟩ : ∃ P, P = x0 + w862646 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = x1 + w838305 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = P - V := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = x0 * w862646 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = x1 * w838305 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = y - z := ⟨_, rfl⟩
  obtain ⟨w486047, hV2⟩ : ∃ w486047, w486047 = 2 * V := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = T + w486047 := ⟨_, rfl⟩
  have hTU : T * U = 2 * W := by subst_vars; linear_combination hr
  set c := w 2 with w839225
  have e1 := h.mul T U
  rw [hTU] at e1
  have e2 := h.mul 2 W
  have w694113 := h.prime
  have w033666 := h.add T w486047
  rw [← hU] at w033666
  have w574061 := h.mul 2 V
  rw [← hV2] at w574061
  have w727708 := w160462 h P V
  rw [← hT] at w727708
  have w586233 := h.add x0 w862646
  rw [← hP] at w586233
  have w734877 := h.add x1 w838305
  rw [← hV] at w734877
  have w089285 := w160462 h y z
  rw [← hW] at w089285
  have w931234 := h.mul x0 w862646
  rw [← hy] at w931234
  have w341140 := h.mul x1 w838305
  rw [← hz] at w341140
  have key : 2 * (x0 * δ x0 + w862646 * δ w862646 - x1 * δ x1 - w838305 * δ w838305) + (x0 + w862646 - x1 - w838305) ^ 2 =
      2 * T ^ 2 - T * V * (δ 2 - 2) - T * (δ U - δ T - δ w486047) - T * (δ w486047 - 2 * δ V - V * δ 2)
      - (δ (2 * W) - T * δ U - U * δ T) + W * (δ 2 - 2) + (δ (2 * W) - 2 * δ W - W * δ 2)
      - 2 * P * ((δ T - δ P + δ V) + (δ P - δ x0 - δ w862646) - (δ V - δ x1 - δ w838305))
      - 2 * T * (δ V - δ x1 - δ w838305)
      + 2 * ((δ W - δ y + δ z) + (δ y - x0 * δ w862646 - w862646 * δ x0)
        - (δ z - x1 * δ w838305 - w838305 * δ x1)) := by
    subst_vars; linear_combination (-1 : F) * hr
  have hM : ∀ {a b : F}, w a ≤ M → w b ≤ M → w (a + b) ≤ M := fun ha hb => w.map_add_le ha hb
  have hPb : w P ≤ M := hP ▸ hM h0 h3
  have w245832 : w V ≤ M := hV ▸ hM h1 h2
  have w789912 : w T ≤ M := hT ▸ w.map_sub_le hPb w245832
  have hyb : w y ≤ M * M := by rw [hy, Valuation.map_mul]; exact mul_le_mul' h0 h3
  have hzb : w z ≤ M * M := by rw [hz, Valuation.map_mul]; exact mul_le_mul' h1 h2
  have w703229 : w W ≤ M * M := hW ▸ w.map_sub_le hyb hzb
  have w041296 : w w486047 = c * w V := by rw [hV2, Valuation.map_mul]
  have w750404 : w T * w U = c * w W := by rw [← Valuation.map_mul, hTU, Valuation.map_mul]
  have hcM : c * w V ≤ M := (mul_le_of_le_one_left' hc).trans w245832
  have w596333 : w T * max (w T) (w w486047) ≤ c * (M * M) := by
    by_cases hlt : w w486047 < w T
    · have hUT : w U = w T := by rw [hU]; exact w.map_add_eq_of_lt_left hlt
      rw [max_eq_left hlt.le]
      calc w T * w T = w T * w U := by rw [hUT]
        _ = c * w W := w750404
        _ ≤ c * (M * M) := mul_le_mul' le_rfl w703229
    · have hle : w T ≤ w w486047 := le_of_not_gt hlt
      rw [max_eq_right hle]
      calc w T * w w486047 ≤ w w486047 * w w486047 := mul_le_mul' hle le_rfl
        _ = (c * w V) * (c * w V) := by rw [w041296]
        _ ≤ (c * M) * M := mul_le_mul' (mul_le_mul' le_rfl w245832) hcM
        _ = c * (M * M) := mul_assoc _ _ _
  have w414016 : w T * w T ≤ c * (M * M) := (mul_le_mul' le_rfl (le_max_left _ _)).trans w596333
  rw [key]
  generalize δ (2 * W) - T * δ U - U * δ T = w926895 at e1 ⊢
  generalize δ (2 * W) - 2 * δ W - W * δ 2 = E2 at e2 ⊢
  generalize δ 2 - 2 = w209888 at w694113 ⊢
  generalize δ U - δ T - δ w486047 = w608183 at w033666 ⊢
  generalize δ w486047 - 2 * δ V - V * δ 2 = w248003 at w574061 ⊢
  generalize δ T - δ P + δ V = E6 at w727708 ⊢
  generalize δ P - δ x0 - δ w862646 = E7 at w586233 ⊢
  generalize δ V - δ x1 - δ w838305 = E8 at w734877 ⊢
  generalize δ W - δ y + δ z = w670005 at w089285 ⊢
  generalize δ y - x0 * δ w862646 - w862646 * δ x0 = w135583 at w931234 ⊢
  generalize δ z - x1 * δ w838305 - w838305 * δ x1 = w458337 at w341140 ⊢
  have w335936 : c * max (w x0) (w w862646) ≤ c * M := mul_le_mul' le_rfl (max_le h0 h3)
  have cM' : c * max (w x1) (w w838305) ≤ c * M := mul_le_mul' le_rfl (max_le h1 h2)
  have w355749 : w E6 ≤ c * M := w727708.trans (mul_le_mul' le_rfl (max_le hPb w245832))
  have w331617 : w E7 ≤ c * M := w586233.trans w335936
  have w709898 : w E8 ≤ c * M := w734877.trans cM'
  have w069654 : w w670005 ≤ c * (M * M) := w089285.trans (mul_le_mul' le_rfl (max_le hyb hzb))
  have w976532 : w w135583 ≤ c * (M * M) := w931234.trans (mul_le_mul' le_rfl (mul_le_mul' h0 h3))
  have w302917 : w w458337 ≤ c * (M * M) := w341140.trans (mul_le_mul' le_rfl (mul_le_mul' h1 h2))
  refine w.map_add_le (w.map_sub_le (w.map_sub_le (w.map_add_le (w.map_add_le (w.map_sub_le
    (w.map_sub_le (w.map_sub_le (w.map_sub_le ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [Valuation.map_mul, Valuation.map_pow, pow_two]
    calc c * (w T * w T) ≤ c * (c * (M * M)) := mul_le_mul' le_rfl w414016
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm
  · rw [Valuation.map_mul, Valuation.map_mul]
    calc w T * w V * w w209888 ≤ M * M * (c * c) := mul_le_mul' (mul_le_mul' w789912 w245832) w694113
      _ = c * c * (M * M) := mul_comm _ _
  · rw [Valuation.map_mul]
    calc w T * w w608183 ≤ w T * (c * max (w T) (w w486047)) := mul_le_mul' le_rfl w033666
      _ = c * (w T * max (w T) (w w486047)) := mul_left_comm _ _ _
      _ ≤ c * (c * (M * M)) := mul_le_mul' le_rfl w596333
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm
  · rw [Valuation.map_mul]
    calc w T * w w248003 ≤ M * (c * (c * M)) := mul_le_mul' w789912 (w574061.trans (mul_le_mul' le_rfl
          (mul_le_mul' le_rfl w245832)))
      _ = c * c * (M * M) := by ac_rfl
  · calc w w926895 ≤ c * (w T * w U) := e1
      _ = c * (c * w W) := by rw [w750404]
      _ ≤ c * (c * (M * M)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl w703229)
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm
  · rw [Valuation.map_mul]
    calc w W * w w209888 ≤ M * M * (c * c) := mul_le_mul' w703229 w694113
      _ = c * c * (M * M) := mul_comm _ _
  · calc w E2 ≤ c * (c * w W) := e2
      _ ≤ c * (c * (M * M)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl w703229)
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm
  · rw [Valuation.map_mul, Valuation.map_mul]
    calc c * w P * w (E6 + E7 - E8) ≤ c * M * (c * M) :=
          mul_le_mul' (mul_le_mul' le_rfl hPb) (w.map_sub_le (w.map_add_le w355749 w331617) w709898)
      _ = c * c * (M * M) := by ac_rfl
  · rw [Valuation.map_mul, Valuation.map_mul]
    calc c * w T * w E8 ≤ c * M * (c * M) := mul_le_mul' (mul_le_mul' le_rfl w789912) w709898
      _ = c * c * (M * M) := by ac_rfl
  · rw [Valuation.map_mul]
    calc c * w (w670005 + w135583 - w458337) ≤ c * (c * (M * M)) :=
          mul_le_mul' le_rfl (w.map_sub_le (w.map_add_le w069654 w976532) w302917)
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm

theorem w489787 (h : w632775 w δ) (hc : w 2 ≤ 1) (a : F) :
    w (a ^ 4 * δ (a ^ 4) - 4 * a ^ 7 * δ a) ≤ w 2 * w a ^ 8 := by
  have f1 := h.mul (a ^ 2) (a ^ 2)
  rw [show a ^ 2 * a ^ 2 = a ^ 4 by ring] at f1
  have f2 := h.mul a a
  rw [show a * a = a ^ 2 by ring] at f2
  have e : a ^ 4 * δ (a ^ 4) - 4 * a ^ 7 * δ a = a ^ 4 * (δ (a ^ 4) - a ^ 2 * δ (a ^ 2) -
      a ^ 2 * δ (a ^ 2)) + 2 * a ^ 6 * (δ (a ^ 2) - a * δ a - a * δ a) := by ring
  rw [e]
  refine w.map_add_le ?_ ?_
  · rw [Valuation.map_mul, Valuation.map_pow]
    calc w a ^ 4 * w (δ (a ^ 4) - a ^ 2 * δ (a ^ 2) - a ^ 2 * δ (a ^ 2))
        ≤ w a ^ 4 * (w 2 * (w (a ^ 2) * w (a ^ 2))) := mul_le_mul' le_rfl f1
      _ = w 2 * w a ^ 8 := by
        rw [Valuation.map_pow, mul_left_comm, ← pow_add, ← pow_add]
  · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
    calc w 2 * w a ^ 6 * w (δ (a ^ 2) - a * δ a - a * δ a) ≤ w 2 * w a ^ 6 * (w a * w a) :=
          mul_le_mul' le_rfl (f2.trans (mul_le_of_le_one_left' hc))
      _ = w 2 * w a ^ 8 := by rw [mul_assoc, ← pow_two, ← pow_add]

end w175995

theorem w175995 : v667774 := by
  intro K F _ _ _ _ _ w δ hw hap
  have h := w175995.w210664 hap
  have hc : w 2 ≤ 1 := hw.le
  have w376289 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).2 two_ne_zero
  have hc0 : (0 : Γ) < w 2 := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 w376289)
  have h4 : w (4 : F) = w 2 * w 2 := by rw [← Valuation.map_mul]; norm_num
  refine ⟨fun a ha => ?_, fun B hB => ?_⟩
  · have hN : ∀ i, w (a i) ≤ n746359 w a := fun i =>
      Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
    have hx : ∀ i, w (a i ^ 4) ≤ n746359 w a ^ 4 := fun i => by
      rw [Valuation.map_pow]; exact pow_le_pow_left' (hN i) 4
    have w359813 := w175995.v537254 h hc (a 0 ^ 4) (a 1 ^ 4) (a 2 ^ 4) (a 3 ^ 4) (n746359 w a ^ 4)
      (hx 0) (hx 1) (hx 2) (hx 3) (by linear_combination ha)
    have hq : ∀ i, w (2 * (a i ^ 4 * δ (a i ^ 4) - 4 * a i ^ 7 * δ (a i))) ≤
        w 2 * w 2 * (n746359 w a ^ 4 * n746359 w a ^ 4) := fun i => by
      rw [Valuation.map_mul]
      calc _ ≤ w 2 * (w 2 * n746359 w a ^ 8) := mul_le_mul' le_rfl ((w175995.w489787 h hc (a i)).trans
            (mul_le_mul' le_rfl (pow_le_pow_left' (hN i) 8)))
        _ = w 2 * w 2 * (n746359 w a ^ 4 * n746359 w a ^ 4) := by rw [← pow_add, mul_assoc]
    rw [← mul_le_mul_iff_right₀ hc0, ← Valuation.map_mul]
    have e : 2 * (4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) -
        a 2 ^ 7 * δ (a 2)) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) =
        (2 * (a 0 ^ 4 * δ (a 0 ^ 4) + a 3 ^ 4 * δ (a 3 ^ 4) - a 1 ^ 4 * δ (a 1 ^ 4) -
          a 2 ^ 4 * δ (a 2 ^ 4)) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2)
        - 2 * (a 0 ^ 4 * δ (a 0 ^ 4) - 4 * a 0 ^ 7 * δ (a 0))
        - 2 * (a 3 ^ 4 * δ (a 3 ^ 4) - 4 * a 3 ^ 7 * δ (a 3))
        + 2 * (a 1 ^ 4 * δ (a 1 ^ 4) - 4 * a 1 ^ 7 * δ (a 1))
        + 2 * (a 2 ^ 4 * δ (a 2 ^ 4) - 4 * a 2 ^ 7 * δ (a 2)) := by
      field_simp; ring
    rw [e]
    calc _ ≤ w 2 * w 2 * (n746359 w a ^ 4 * n746359 w a ^ 4) := w.map_add_le (w.map_add_le (w.map_sub_le
            (w.map_sub_le w359813 (hq 0)) (hq 3)) (hq 1)) (hq 2)
      _ = w 2 * (w 2 * n746359 w a ^ 8) := by rw [mul_assoc, ← pow_add]
  · have hB1 : w B ≤ 1 := by
      rw [show B = (B - 1) + 1 by ring]
      exact w.map_add_le hB.le (by rw [Valuation.map_one])
    obtain ⟨s, hs⟩ : ∃ s, s = B - 1 := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = s * (s + 2) := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = q * (q + 2) := ⟨_, rfl⟩
    have hq' : q = B ^ 2 - 1 := by subst_vars; ring
    have hQ' : Q = B ^ 4 - 1 := by subst_vars; ring
    have hbe : B ^ 8 - 1 = Q * (Q + 2) := by subst_vars; ring
    have hs1 : w s ≤ 1 := hs ▸ hB.le
    have w704588 : ∀ X : F, w X ≤ 1 → w (X * (X + 2)) ≤ 1 := fun X hX => by
      rw [Valuation.map_mul]
      exact mul_le_one' hX (w.map_add_le hX hc)
    have w094685 : w q ≤ 1 := hq ▸ w704588 s hs1
    have w146387 : w Q ≤ 1 := hQ ▸ w704588 q w094685
    have w979360 := w175995.v791119 h s
    rw [← hq] at w979360
    have G2 := w175995.v791119 h q
    rw [← hQ] at G2
    have w792351 := w175995.v791119 h Q
    have w465394 := w175995.w160462 h B 1
    rw [← hs, Valuation.map_one, max_eq_right hB1, mul_one] at w465394
    have d1 := w175995.w286405 h
    rw [← mul_le_mul_iff_right₀ hc0, ← Valuation.map_mul, hbe, ← hq', ← hQ']
    have e : 2 * (δ (Q * (Q + 2)) / 2 - 4 * B ^ 7 * δ B - Q) =
        2 * (4 * B ^ 7 * (δ s - δ B + δ 1)) - 2 * (4 * B ^ 7 * δ 1) + 2 * (4 * B ^ 6 * s)
        + 2 * (2 * B ^ 6 * (δ q - 2 * (s + 1) * δ s - 2 * s)) + 2 * (2 * B ^ 4 * q)
        + 2 * (B ^ 4 * (δ Q - 2 * (q + 1) * δ q - 2 * q))
        + (δ (Q * (Q + 2)) - 2 * (Q + 1) * δ Q - 2 * Q) := by
      field_simp
      subst hQ hq hs
      ring
    rw [e]
    set c := w 2 with w839225
    generalize δ s - δ B + δ 1 = w160042 at w465394 ⊢
    generalize δ q - 2 * (s + 1) * δ s - 2 * s = A1 at w979360 ⊢
    generalize δ Q - 2 * (q + 1) * δ q - 2 * q = A2 at G2 ⊢
    generalize δ (Q * (Q + 2)) - 2 * (Q + 1) * δ Q - 2 * Q = w800264 at w792351 ⊢
    have w336380 : w (4 * B ^ 7) ≤ c * c := by
      rw [Valuation.map_mul, h4, Valuation.map_pow]
      exact mul_le_of_le_one_right' (pow_le_one' hB1 7)
    have w031654 : w (4 * B ^ 6) ≤ c * c := by
      rw [Valuation.map_mul, h4, Valuation.map_pow]
      exact mul_le_of_le_one_right' (pow_le_one' hB1 6)
    have hc1 : c * c ≤ c := mul_le_of_le_one_right' hc
    set w488775 := max (w (2 * q)) (max (w 4) (w (Q * (Q + 2)))) with w259668
    have w579916 : c * c ≤ w488775 := h4 ▸ le_max_of_le_right (le_max_left _ _)
    have w969836 : c * w q ≤ w488775 := by rw [← Valuation.map_mul]; exact le_max_left _ _
    have w731930 : ∀ Y : F, w Y ≤ w488775 → w (2 * Y) ≤ c * w488775 := fun Y hY => by
      rw [Valuation.map_mul]; exact mul_le_mul' le_rfl hY
    refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_sub_le
      (w731930 _ ?_) (w731930 _ ?_)) (w731930 _ ?_)) (w731930 _ ?_)) (w731930 _ ?_)) (w731930 _ ?_)) ?_
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_right' (w465394.trans hc)).trans (w336380.trans w579916)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_right' (d1.trans hc)).trans (w336380.trans w579916)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_right' (hs1)).trans (w031654.trans w579916)
    · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
      refine le_trans ?_ w579916
      calc c * w B ^ 6 * w A1 ≤ c * 1 * (c * 1) := mul_le_mul' (mul_le_mul' le_rfl
            (pow_le_one' hB1 6)) (w979360.trans (mul_le_mul' le_rfl (mul_le_one' hs1 (max_le hs1 hc))))
        _ = c * c := by simp only [mul_one]
    · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
      calc c * w B ^ 4 * w q ≤ c * 1 * w q := mul_le_mul' (mul_le_mul' le_rfl
            (pow_le_one' hB1 4)) le_rfl
        _ ≤ w488775 := by rw [mul_one]; exact w969836
    · rw [Valuation.map_mul, Valuation.map_pow]
      calc w B ^ 4 * w A2 ≤ 1 * (c * (w q * 1)) := mul_le_mul' (pow_le_one' hB1 4)
            (G2.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (max_le w094685 hc))))
        _ ≤ w488775 := by rw [one_mul, mul_one]; exact w969836
    · refine w792351.trans (mul_le_mul' le_rfl ?_)
      by_cases hlt : c < w Q
      · rw [max_eq_left hlt.le]
        have : w (Q + 2) = w Q := w.map_add_eq_of_lt_left hlt
        calc w Q * w Q = w Q * w (Q + 2) := by rw [this]
          _ = w (Q * (Q + 2)) := (Valuation.map_mul _ _ _).symm
          _ ≤ w488775 := le_max_of_le_right (le_max_right _ _)
      · rw [max_eq_right (le_of_not_gt hlt)]
        exact (mul_le_mul' (le_of_not_gt hlt) le_rfl).trans w579916


end w439130.w376741
