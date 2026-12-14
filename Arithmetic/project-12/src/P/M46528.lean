import P.M60413

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554 Polynomial Equiv
open Classical

namespace w881148

section

theorem w051171 (γ : Γ) (h : γ ≠ 0) (h0 : w553964 γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0:ℝ), -w875373 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h0 ⊢
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext <;> simp [h0]

theorem w650837 (γ : Γ) (n : ℕ) : w875373 (γ ^ n) = n * w875373 γ := by
  rcases eq_or_ne γ 0 with rfl | h
  · rcases n with _ | n
    · simp only [pow_zero, w875373]
      split_ifs with h
      · simp
      · exact rfl
    · simp [w875373]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [← WithZero.coe_pow]
  simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_pow]
  simp

theorem w721335 (γ : Γ) (h : γ ≠ 0) (h0 : w553964 γ = 0) (h1 : w875373 γ = 1) (n : ℤ) :
    γ ^ n = ((Multiplicative.ofAdd (toLex ((0:ℝ), -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [w051171 γ h h0, h1, ← WithZero.coe_zpow, ← ofAdd_zsmul]
  congr 1
  change toLex (n • ((0:ℝ), (-1:ℤ))) = _
  simp
  rfl

variable {F : Type} [Field F] {v : Valuation F Γ} {t : F}

theorem w087482 (ht : w875373 (v t) = 1) : v t ≠ 0 := by
  intro h; rw [h] at ht; simp [w875373] at ht

theorem w226623 (w573381 : ∀ g, w553964 (v g) = 0) (ht : w875373 (v t) = 1) (n : ℤ) : w875373 (v t ^ n) = n := by
  rw [w721335 _ (w087482 ht) (w573381 t) ht n]
  simp [w875373]

theorem w814202 (w573381 : ∀ g, w553964 (v g) = 0) (ht : w875373 (v t) = 1) : v t < 1 := by
  have := w721335 _ (w087482 ht) (w573381 t) ht 1
  rw [zpow_one] at this
  rw [this, ← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
  change toLex ((0:ℝ), (-1:ℤ)) < toLex (0, 0)
  rw [Prod.Lex.toLex_lt_toLex]
  right; exact ⟨rfl, by norm_num⟩

theorem v994837 (w573381 : ∀ g, w553964 (v g) = 0) (ht : w875373 (v t) = 1) {g : F} (hg : g ≠ 0) :
    v g = v t ^ w875373 (v g) := by
  rw [w721335 _ (w087482 ht) (w573381 t) ht, ← w051171 _ ((map_ne_zero v).mpr hg) (w573381 g)]

theorem v171196 (w573381 : ∀ g, w553964 (v g) = 0) (ht : w875373 (v t) = 1) {g : F} (hg : g ≠ 0) (n : ℤ) :
    v g ≤ v t ^ n ↔ n ≤ w875373 (v g) := by
  rw [v994837 w573381 ht hg, zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.mpr (w087482 ht))
      (w814202 w573381 ht),
    ← v994837 w573381 ht hg]

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v : Valuation F Γ} {t : F}

structure w579524 (D : Derivation K F F) (δ q : F → F) (v : Valuation F Γ) (t : F) : Prop where
  w473521 : ∀ g, w553964 (v g) = 0
  ht : w875373 (v t) = 1
  hD : ∀ g, D g ≠ 0 → (0 ≤ w875373 (v g) → 0 ≤ w875373 (v (D g))) ∧ -1 ≤ w875373 (v (D g)) - w875373 (v g)
  hδ : ∀ g, v (δ g) ≤ v g
  hq : ∀ g, v (q g) ≤ v g ^ 2
  two : v 2 = 1

section
variable (ht : w875373 (v t) = 1) (w573381 : ∀ g, w553964 (v g) = 0)
include ht w573381

theorem w221899 {x y : F} {a b : ℤ} (hx : v x ≤ v t ^ a) (hy : v y ≤ v t ^ b) :
    v (x * y) ≤ v t ^ (a + b) := by
  rw [map_mul, zpow_add₀ (w087482 ht)]; exact mul_le_mul' hx hy

theorem w202979 {x : F} {a b : ℤ} (hx : v x ≤ v t ^ a) (hb : b ≤ a) : v x ≤ v t ^ b :=
  hx.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.mpr (w087482 ht)) (w814202 w573381 ht).le hb)

theorem w925231 {x y : F} {a b c : ℤ} (hx : v x ≤ v t ^ a) (hy : v y ≤ v t ^ b) (ha : c ≤ a)
    (hb : c ≤ b) :
    v (x + y) ≤ v t ^ c :=
  v.map_add_le (w202979 ht w573381 hx ha) (w202979 ht w573381 hy hb)

theorem v381367 {x y : F} {a b c : ℤ} (hx : v x ≤ v t ^ a) (hy : v y ≤ v t ^ b) (ha : c ≤ a)
    (hb : c ≤ b) :
    v (x - y) ≤ v t ^ c :=
  v.map_sub_le (w202979 ht w573381 hx ha) (w202979 ht w573381 hy hb)

theorem v057790 {x : F} {a : ℤ} (hx : v x ≤ v t ^ a) (n : ℕ) : v (x ^ n) ≤ v t ^ (n * a) := by
  rw [map_pow, mul_comm, zpow_mul, zpow_natCast]
  exact pow_le_pow_left₀ zero_le hx n

theorem w837168 {g : F} (hg : g ≠ 0) : v g ≤ v t ^ w875373 (v g) := le_of_eq (v994837 w573381 ht hg)

theorem w038499 {g : F} (hg : g ≠ 0) : v g⁻¹ ≤ v t ^ (-w875373 (v g)) := by
  rw [map_inv₀, v994837 w573381 ht hg, zpow_neg, w226623 w573381 ht]

end

variable {D : Derivation K F F} {δ q : F → F}

theorem w956954 (e : w579524 D δ q v t) {x : F} {a : ℤ} (hx : v x ≤ v t ^ a) : v (x / 2) ≤ v t ^ a := by
  rw [map_div₀, e.two, div_one]; exact hx

theorem w365524 (e : w579524 D δ q v t) (g : F) : v (δ g / g) ≤ v t ^ (0 : ℤ) := by
  rw [zpow_zero, map_div₀]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr hg))).mpr (e.hδ g)

theorem w810407 (e : w579524 D δ q v t) (g : F) : v (q g / g ^ 2) ≤ v t ^ (0 : ℤ) := by
  rw [zpow_zero, map_div₀]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr (pow_ne_zero 2 hg)))).mpr
    (by rw [map_pow]; exact e.hq g)

theorem w879403 (e : w579524 D δ q v t) {g : F} (hg : g ≠ 0) (n : ℤ) (hn : 1 ≤ n ∨ (0 ≤ n ∧ w875373 (v g) = 0)) :
    v (v407895 D g) ≤ v t ^ (-n) := by
  unfold v407895
  by_cases w105040 : D g = 0
  · simp [w105040]
  have h12 := e.hD g w105040
  rw [map_div₀, v994837 e.w473521 e.ht w105040, v994837 e.w473521 e.ht hg, ← zpow_sub₀ (w087482 e.ht)]
  apply zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.mpr (w087482 e.ht)) (w814202 e.w473521 e.ht).le
  rcases hn with hn | ⟨hn, h0⟩
  · omega
  · have := h12.1 (by omega); omega

theorem w160069 (e : w579524 D δ q v t) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {n : ℤ}
    (h1 : v (v407895 D g) ≤ v t ^ (-n)) (h2 : v (v407895 D h) ≤ v t ^ (-n)) : v (w403562 D δ g h) ≤ v t ^
        (-n) := by
  have : w403562 D δ g h = (δ g / g * v407895 D h - δ h / h * v407895 D g) / 2 := by
    unfold w403562 symbol v407895; field_simp
  rw [this]
  refine w956954 e (v381367 e.ht e.w473521 (w221899 e.ht e.w473521 (w365524 e g) h2) (w221899 e.ht e.w473521
      (w365524 e h) h1) ?_ ?_) <;> omega

theorem w438391 (e : w579524 D δ q v t) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {n : ℤ}
    (h1 : v (v407895 D g) ≤ v t ^ (-n)) (h2 : v (v407895 D h) ≤ v t ^ (-n)) :
    v (v489398 D δ q g h) ≤ v t ^ (-n + -n) := by
  have hj := w160069 e hg hh h1 h2
  unfold v489398
  have ht := e.ht; have w573381 := e.w473521
  refine w925231 (c := -n + -n) ht w573381 (w925231 (c := -n + -n) ht w573381 (w925231 (c := -n + -n) ht w573381 (v057790 ht w573381 hj 2)
    (w221899 ht w573381 (w810407 e g) (v057790 ht w573381 h2 2)) ?_ ?_) (w221899 ht w573381 (w810407 e h) (v057790 ht w573381 h1 2)) ?_ ?_)
    (w221899 ht w573381 h1 h2) ?_ ?_ <;> push_cast <;> omega

end

section

variable {F : Type} [Field F]

theorem w947218 {L : List F} {x : F} (hx : x ∈ L) {N : ℕ} (n : ℤ) (hn : |n| ≤ N) :
    x ^ n ∈ w111896 N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then n else 0, fun j => ?_, ?_⟩
  · show |(if j = i then n else 0)| ≤ _
    split_ifs <;> simp [hn]
  · rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp

theorem w569029 {L : List F} (e : Fin L.length → ℤ) (h : ∏ i, L.get i ^ e i ≠ 0)
    (i : Fin L.length)
    (hi : L.get i = 0) : e i = 0 := by
  by_contra he
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; exact zero_zpow _ he))

theorem w168715 {L : List F} {a b : ℕ} {g h : F} (hg : g ∈ w111896 a L) (hh : h ∈ w111896 b L)
    (w586492 : g ≠ 0)
    (h0 : h ≠ 0) : g * h ∈ w111896 (a + b) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨e', w681963, rfl⟩ := hh
  refine ⟨e + e', fun i => ?_, ?_⟩
  · simp only [Pi.add_apply]; push_cast
    exact (abs_add_le _ _).trans (add_le_add (he i) (w681963 i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases eq_or_ne (L.get i) 0 with hi | hi
    · simp [w569029 e w586492 i hi, w569029 e' h0 i hi]
    · simp only [Pi.add_apply]; rw [zpow_add₀ hi]

theorem v319936 {L : List F} {a b : ℕ} (hab : a ≤ b) {g : F}
    (hg : g ∈ w111896 a L) : g ∈ w111896 b L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast hab), rfl⟩

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}

theorem w471959 {x : F} (hx : x ∈ L) : x ∈ w111896 400 L := by
  have := w947218 hx (N := 400) 1 (by norm_num)
  rwa [zpow_one] at this

theorem w752792 (w573381 : ∀ g, w553964 (v g) = 0) (ht : w875373 (v t) = 1) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w875373 (v (x / y)) = w875373 (v x) - w875373 (v y) := by
  rw [map_div₀, v994837 w573381 ht hx, v994837 w573381 ht hy, ← zpow_sub₀ (w087482 ht)]
  simp only [w226623 w573381 ht]

theorem w345936 (w573381 : ∀ g, w553964 (v g) = 0) (ht : w875373 (v t) = 1)
    (hT : ∀ g ∈ w111896 400 L, w875373 (w g) = w875373 (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {x y : F} (hx : x ∈ L) (hy : y ∈ L) (x0 : x ≠ 0) (w253539 : y ≠ 0) (hxy : w x ≤ w y) :
    w875373 (v y) ≤ w875373 (v x) := by
  have hm : x * y ^ (-1 : ℤ) ∈ w111896 400 L := by
    have := w168715 (w947218 hx (N := 1) 1 (by norm_num)) (w947218 hy (N := 1) (-1)
        (by norm_num))
      (zpow_ne_zero _ x0) (zpow_ne_zero _ w253539)
    rw [zpow_one] at this
    exact v319936 (by norm_num) this
  have hw : w (x * y ^ (-1 : ℤ)) ≤ 1 := by
    rw [map_mul, map_zpow₀, zpow_neg_one, ← div_eq_mul_inv]
    exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero w).mpr w253539))).mpr hxy
  have hv1 := (hT _ hm).2 hw
  rw [map_mul, map_zpow₀, zpow_neg_one, ← div_eq_mul_inv,
    div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr w253539))] at hv1
  rwa [v994837 w573381 ht w253539, v171196 w573381 ht x0] at hv1

theorem w911380 (hT : ∀ g ∈ w111896 400 L, w875373 (w g) = w875373 (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {x y : F} (hx : x ∈ L) (hy : y ∈ L) (hxy : w x = w y) : w875373 (v x) = w875373 (v y) := by
  rw [← (hT x (w471959 hx)).1, ← (hT y (w471959 hy)).1, hxy]

theorem w705004 (w573381 : ∀ g, w553964 (v g) = 0) (ht : w875373 (v t) = 1)
    (hT : ∀ g ∈ w111896 400 L, w875373 (w g) = w875373 (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {X : F} (hX : X ∈ w111896 400 L) (w214124 : X ≠ 0) {N : ℤ} (hN : v X ≤ v t ^ N) : N ≤ w875373 (w X) := by
  rw [(hT X hX).1]; exact (v171196 w573381 ht w214124 N).mp hN

theorem w640327 (u : Fin 4 → F) (hu : ∀ i, u i ∈ L) (u0 : ∀ i, u i ≠ 0) {M : F} (hM : M ∈ L)
    (M0 : M ≠ 0)
    (k : ℕ) (hk : k ≤ 8) :
    u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) * u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * M ^ (7 : ℤ) * u 0 ^ (-(k : ℤ))
      ∈ w111896 400 L := by
  have s := fun i (n : ℤ) => w947218 (hu i) (N := n.natAbs) n (by simp)
  have z := fun i (n : ℤ) => zpow_ne_zero n (u0 i)
  have h := w168715 (w168715 (w168715 (w168715 (w168715 (s 0 2) (s 1 2) (z 0 2) (z 1 2))
      (s 2 2)
    (by simp [u0]) (z 2 2)) (s 3 2) (by simp [u0]) (z 3 2))
    (w947218 hM (N := 7) 7 (by norm_num)) (by simp [u0]) (zpow_ne_zero _ M0)) (s 0 (-(k : ℤ)))
    (by simp [u0, M0]) (z 0 _)
  exact v319936 (by simp; omega) h

theorem w178402 (m : Fin 4 → ℤ) (h1 : 7 ∣ m 1 - m 0) (h2 : 7 ∣ m 2 - m 0) (h3 : 7 ∣ m 3 - m 0) :
    ∀ i j, 7 ∣ m i - m j := by
  have h : ∀ i, 7 ∣ m i - m 0 := by
    intro i; fin_cases i
    · simp
    · exact h1
    · exact h2
    · exact h3
  intro i j
  have := dvd_sub (h i) (h j)
  rwa [sub_sub_sub_cancel_right] at this

theorem w530720 (m : Fin 4 → ℤ) (h : ∃ j, ∀ i, m i = m j ∨ m j + 7 ≤ m i) :
    ∃ w544947, (m 0 = w544947 ∨ w544947 + 7 ≤ m 0) ∧ (m 1 = w544947 ∨ w544947 + 7 ≤ m 1) ∧ (m 2 = w544947 ∨ w544947 + 7 ≤ m 2) ∧
      (m 3 = w544947 ∨ w544947 + 7 ≤ m 3) ∧ (m 0 = w544947 ∨ m 1 = w544947 ∨ m 2 = w544947 ∨ m 3 = w544947) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨m j, hj 0, hj 1, hj 2, hj 3, ?_⟩
  fin_cases j <;> simp

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem w960425 (w573381 : ∀ g, w553964 (v g) = 0) (ht : w875373 (v t) = 1) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w875373 (v (-x / y)) = w875373 (v x) - w875373 (v y) := by
  rw [neg_div, Valuation.map_neg, w752792 w573381 ht hx hy]

theorem w201681 (e : w579524 D δ q v t) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v (v407895 D (x / y)) ≤ v t ^ (-(if w875373 (v x) = w875373 (v y) then 0 else 1 : ℤ)) := by
  apply w879403 e (div_ne_zero hx hy)
  split_ifs with h
  · right; rw [w752792 e.w473521 e.ht hx hy]; omega
  · left; rfl

theorem w681276 (e : w579524 D δ q v t) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v (v407895 D (-x / y)) ≤ v t ^ (-(if w875373 (v x) = w875373 (v y) then 0 else 1 : ℤ)) := by
  have : v407895 D (-x / y) = v407895 D (x / y) := by
    unfold v407895; rw [neg_div, map_neg, neg_div_neg_eq]
  rw [this]; exact w201681 e hx hy

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem w704845 (e : w579524 D δ q v t) (hT : ∀ g ∈ w111896 400 L, w875373 (w g) = w875373 (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0) (hL : ∀ i, u i ∈ L) (hM : v674267 D δ q u ∈ L)
    (hmax : w (u 0) = n746359 w u)
    (w552858 : ∃ j, ∀ i, w875373 (v (u i)) = w875373 (v (u j)) ∨ w875373 (v (u j)) + 7 ≤ w875373 (v (u i)))
    (hX : (∏ i, u i) ^ 2 * (v674267 D δ q u / u 0) ^ 7 / u 0 ≠ 0) :
    0 ≤ w875373 (w ((∏ i, u i) ^ 2 * (v674267 D δ q u / u 0) ^ 7 / u 0)) ∧
    (w875373 (w ((∏ i, u i) ^ 2 * (v674267 D δ q u / u 0) ^ 7 / u 0)) = 0 →
      ∀ i j, 7 ∣ w875373 (v (u i)) - w875373 (v (u j))) := by
  have w573381 := e.w473521; have ht := e.ht
  have w646646 : v674267 D δ q u ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1 : (∏ i, u i) ^ 2 * (v674267 D δ q u / u 0) ^ 7 / u 0 = u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) *
      u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * v674267 D δ q u ^ (7 : ℤ) * u 0 ^ (-((8 : ℕ) : ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2 : (∏ i, u i) ^ 2 * (v674267 D δ q u / u 0) ^ 7 / u 0 =
      u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * v674267 D δ q u ^ 7 * (u 0)⁻¹ ^ 8 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm : (∏ i, u i) ^ 2 * (v674267 D δ q u / u 0) ^ 7 / u 0 ∈ w111896 400 L := by
    rw [h1]; exact w640327 u hL w713276 hM w646646 8 (by norm_num)
  have w159613 : ∀ j, w875373 (v (u 0)) ≤ w875373 (v (u j)) := fun j =>
    w345936 w573381 ht hT (hL j) (hL 0) (w713276 j) (w713276 0)
      (hmax ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  obtain ⟨w544947, a0, a1, a2, a3, w141433⟩ := w530720 (fun i => w875373 (v (u i))) w552858
  have m1 := w159613 1; have w066881 := w159613 2; have w894543 := w159613 3
  set n : ℤ := if w875373 (v (u 1)) = w875373 (v (u 3)) ∧ w875373 (v (u 2)) = w875373 (v (u 3)) then 0 else 1 with hn
  have hn' : (n = 0 ∧ w875373 (v (u 1)) = w875373 (v (u 3)) ∧ w875373 (v (u 2)) = w875373 (v (u 3))) ∨ n = 1 := by
    rw [hn]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have hf : v (v674267 D δ q u) ≤ v t ^ (-n + -n) := by
    unfold v674267
    refine w438391 e (div_ne_zero (neg_ne_zero.mpr (w713276 1)) (w713276 3))
      (div_ne_zero (neg_ne_zero.mpr (w713276 2)) (w713276 3))
      (w202979 ht w573381 (w681276 e (w713276 1) (w713276 3)) ?_) (w202979 ht w573381 (w681276 e (w713276 2) (w713276 3)) ?_)
    · split_ifs <;> omega
    · split_ifs <;> omega
  have hb := w221899 ht w573381 (w221899 ht w573381 (w221899 ht w573381 (w221899 ht w573381 (w221899 ht w573381 (v057790 ht w573381 (w837168 ht w573381 (w713276 0)) 2)
    (v057790 ht w573381 (w837168 ht w573381 (w713276 1)) 2)) (v057790 ht w573381 (w837168 ht w573381 (w713276 2)) 2))
    (v057790 ht w573381 (w837168 ht w573381 (w713276 3)) 2)) (v057790 ht w573381 hf 7)) (v057790 ht w573381 (w038499 ht w573381 (w713276 0)) 8)
  rw [← h2] at hb
  have hfin := w705004 w573381 ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => w178402 (fun i => w875373 (v (u i))) ?_ ?_ ?_⟩ <;> omega

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem w313308 (e : w579524 D δ q v t) (hT : ∀ g ∈ w111896 400 L, w875373 (w g) = w875373 (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0) (hL : ∀ i, u i ∈ L)
    (hM : u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + v407895 D (u 1 / u 3) * w868153 D u / u 2 ∈ L)
    (w188816 : w (u 2) = n746359 w u) (w084372 : w (u 3) = n746359 w u)
    (w552858 : ∃ j, ∀ i, w875373 (v (u i)) = w875373 (v (u j)) ∨ w875373 (v (u j)) + 7 ≤ w875373 (v (u i)))
    (hX : (∏ i, u i) ^ 2 *
      (u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + v407895 D
          (u 1 / u 3) * w868153 D u / u 2) ^ 7 / u 0 ≠ 0) :
    0 ≤ w875373 (w ((∏ i, u i) ^ 2 *
      (u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + v407895 D
          (u 1 / u 3) * w868153 D u / u 2) ^ 7 / u 0)) ∧
    (w875373 (w ((∏ i, u i) ^ 2 *
      (u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + v407895 D
          (u 1 / u 3) * w868153 D u / u 2) ^ 7 / u 0)) = 0 →
      ∀ i j, 7 ∣ w875373 (v (u i)) - w875373 (v (u j))) := by
  have w573381 := e.w473521; have ht := e.ht
  set M := u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + v407895 D
      (u 1 / u 3) * w868153 D u / u 2 with w357003
  have w646646 : M ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1 : (∏ i, u i) ^ 2 * M ^ 7 / u 0 = u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) *
      u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * M ^ (7 : ℤ) * u 0 ^ (-((1 : ℕ) : ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2 : (∏ i, u i) ^ 2 * M ^ 7 / u 0 =
      u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * M ^ 7 * (u 0)⁻¹ ^ 1 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm : (∏ i, u i) ^ 2 * M ^ 7 / u 0 ∈ w111896 400 L := by
    rw [h1]; exact w640327 u hL w713276 hM w646646 1 (by norm_num)
  have w159613 : ∀ j, w875373 (v (u 2)) ≤ w875373 (v (u j)) := fun j =>
    w345936 w573381 ht hT (hL j) (hL 2) (w713276 j) (w713276 2)
      (w188816 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  have w855199 : ∀ j, w875373 (v (u 3)) ≤ w875373 (v (u j)) := fun j =>
    w345936 w573381 ht hT (hL j) (hL 3) (w713276 j) (w713276 3)
      (w084372 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  obtain ⟨w544947, a0, a1, a2, a3, w141433⟩ := w530720 (fun i => w875373 (v (u i))) w552858
  have m0 := w159613 0; have m1 := w159613 1; have w894543 := w159613 3; have w066881 := w855199 2
  have w221939 : v674267 D δ q (u ∘ Equiv.swap 0 2) = v489398 D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    simp [v674267, Equiv.swap_apply_of_ne_of_ne]
  set n1 : ℤ := if w875373 (v (u 1)) = w875373 (v (u 3)) ∧ w875373 (v (u 0)) = w875373 (v (u 3)) then 0 else 1 with hn1
  have w258206 : (n1 = 0 ∧ w875373 (v (u 1)) = w875373 (v (u 3)) ∧ w875373 (v (u 0)) = w875373 (v (u 3))) ∨ n1 = 1 := by
    rw [hn1]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set w570428 : ℤ := if w875373 (v (u 1)) = w875373 (v (u 3)) then 0 else 1 with hn2
  have w419106 : (w570428 = 0 ∧ w875373 (v (u 1)) = w875373 (v (u 3))) ∨ w570428 = 1 := by
    rw [hn2]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set w074350 : ℤ := if w875373 (v (u 0)) = w875373 (v (u 1)) then 0 else 1 with hn3
  have w682761 : (w074350 = 0 ∧ w875373 (v (u 0)) = w875373 (v (u 1))) ∨ w074350 = 1 := by
    rw [hn3]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have hf : v (v674267 D δ q (u ∘ Equiv.swap 0 2)) ≤ v t ^ (-n1 + -n1) := by
    rw [w221939]
    refine w438391 e (div_ne_zero (neg_ne_zero.mpr (w713276 1)) (w713276 3))
      (div_ne_zero (neg_ne_zero.mpr (w713276 0)) (w713276 3))
      (w202979 ht w573381 (w681276 e (w713276 1) (w713276 3)) ?_) (w202979 ht w573381 (w681276 e (w713276 0) (w713276 3)) ?_)
    · split_ifs <;> omega
    · split_ifs <;> omega
  have w857782 : v (u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2) ≤
      v t ^ (w875373 (v (u 0)) + (-n1 + -n1) + 2 * -w875373 (v (u 2))) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact w221899 ht w573381 (w221899 ht w573381 (w837168 ht w573381 (w713276 0)) hf) (v057790 ht w573381 (w038499 ht w573381 (w713276 2)) 2)
  have w152636 : v (w868153 D u) ≤ v t ^ (-w074350) := by
    unfold w868153
    refine w925231 ht w573381 (w201681 e (w713276 0) (w713276 1)) (w201681 e (w713276 2) (w713276 3)) le_rfl ?_
    split_ifs <;> omega
  have w944431 : v (v407895 D (u 1 / u 3) * w868153 D u / u 2) ≤ v t ^ (-w570428 + -w074350 + -w875373 (v (u 2))) := by
    rw [div_eq_mul_inv]
    exact w221899 ht w573381 (w221899 ht w573381 (w201681 e (w713276 1) (w713276 3)) w152636) (w038499 ht w573381 (w713276 2))
  have hE := w925231 ht w573381 w857782 w944431 (min_le_left _ _) (min_le_right _ _)
  rw [← w357003] at hE
  have hb := w221899 ht w573381 (w221899 ht w573381 (w221899 ht w573381 (w221899 ht w573381 (w221899 ht w573381 (v057790 ht w573381 (w837168 ht w573381 (w713276 0)) 2)
    (v057790 ht w573381 (w837168 ht w573381 (w713276 1)) 2)) (v057790 ht w573381 (w837168 ht w573381 (w713276 2)) 2))
    (v057790 ht w573381 (w837168 ht w573381 (w713276 3)) 2)) (v057790 ht w573381 hE 7)) (v057790 ht w573381 (w038499 ht w573381 (w713276 0)) 1)
  rw [← h2] at hb
  have hfin := w705004 w573381 ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => w178402 (fun i => w875373 (v (u i))) ?_ ?_ ?_⟩ <;> omega

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem w634920 (e : w579524 D δ q v t) (hT : ∀ g ∈ w111896 400 L, w875373 (w g) = w875373 (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0) (hsum : ∑ i, u i = 0) (w254759 : u 0 + u 1 ≠ 0)
        (hL : ∀ i, u i ∈ L)
    (w484460 : u 0 + u 1 ∈ L) (hM : w057948 D δ q u ∈ L) (hN : w623087 D w u)
    (w552858 : ∃ j, ∀ i, w875373 (v (u i)) = w875373 (v (u j)) ∨ w875373 (v (u j)) + 7 ≤ w875373 (v (u i)))
    (hX : (∏ i, u i) ^ 2 * (w057948 D δ q u / u 0) ^ 7 / u 0 ≠ 0) :
    0 ≤ w875373 (w ((∏ i, u i) ^ 2 * (w057948 D δ q u / u 0) ^ 7 / u 0)) ∧
    (w875373 (w ((∏ i, u i) ^ 2 * (w057948 D δ q u / u 0) ^ 7 / u 0)) = 0 →
      ∀ i j, 7 ∣ w875373 (v (u i)) - w875373 (v (u j))) := by
  have w573381 := e.w473521; have ht := e.ht
  obtain ⟨-, hn1, hn3⟩ := hN
  have w646646 : w057948 D δ q u ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1 : (∏ i, u i) ^ 2 * (w057948 D δ q u / u 0) ^ 7 / u 0 = u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) *
      u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * w057948 D δ q u ^ (7 : ℤ) * u 0 ^ (-((8 : ℕ) : ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2 : (∏ i, u i) ^ 2 * (w057948 D δ q u / u 0) ^ 7 / u 0 =
      u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * w057948 D δ q u ^ 7 * (u 0)⁻¹ ^ 8 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm : (∏ i, u i) ^ 2 * (w057948 D δ q u / u 0) ^ 7 / u 0 ∈ w111896 400 L := by
    rw [h1]; exact w640327 u hL w713276 hM w646646 8 (by norm_num)
  obtain ⟨w544947, a0, a1, a2, a3, w141433⟩ := w530720 (fun i => w875373 (v (u i))) w552858
  rw [Fin.sum_univ_four] at hsum
  have hw01 : w (u 0) = w (u 1) := by
    have := w.map_sub_eq_of_lt_right hn1
    rwa [add_sub_cancel_right] at this
  have w803544 : w (u 2) = w (u 3) := by
    have h23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    have : w (u 2 + u 3) < w (u 3) := by rw [h23, Valuation.map_neg]; exact hn3
    have := w.map_sub_eq_of_lt_right this
    rwa [add_sub_cancel_right] at this
  have w704676 := w911380 hT (hL 0) (hL 1) hw01
  have w417024 := w911380 hT (hL 2) (hL 3) w803544
  have s1 := w345936 w573381 ht hT w484460 (hL 1) w254759 (w713276 1) hn1.le
  have w624511 := w345936 w573381 ht hT w484460 (hL 3) w254759 (w713276 3) hn3.le
  set s := w875373 (v (u 0 + u 1))
  set w535036 : ℤ := if w875373 (v (u 1)) = w875373 (v (u 3)) then 0 else 1 with w446949
  have w377432 : (w535036 = 0 ∧ w875373 (v (u 1)) = w875373 (v (u 3))) ∨ w535036 = 1 := by
    rw [w446949]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set nb : ℤ := if s = w875373 (v (u 3)) then 0 else 1 with hnb
  set w824006 : ℤ := if w875373 (v (u 1)) = w875373 (v (u 3)) ∧ s = w875373 (v (u 3)) then 0 else 1 with w484146
  have w035044 : (w824006 = 0 ∧ w875373 (v (u 1)) = w875373 (v (u 3)) ∧ s = w875373 (v (u 3))) ∨ w824006 = 1 := by
    rw [w484146]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have w055743 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero w254759 (w713276 3)
  have w416294 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (w713276 1)) (w713276 3)
  have hvb : v ((u 0 + u 1) / u 3) ≤ v t ^ (s - w875373 (v (u 3))) := by
    have := w837168 ht w573381 w055743; rwa [w752792 w573381 ht w254759 (w713276 3)] at this
  have w190741 : v (v407895 D (-u 1 / u 3)) ≤ v t ^ (-w535036) := w681276 e (w713276 1) (w713276 3)
  have w559446 : v (v407895 D ((u 0 + u 1) / u 3)) ≤ v t ^ (-nb) := w201681 e w254759 (w713276 3)
  have hf : v (v489398 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤ v t ^ (-w824006 + -w824006) := by
    refine w438391 e w416294 w055743 (w202979 ht w573381 w190741 ?_) (w202979 ht w573381 w559446 ?_)
    · simp only [w484146, w446949]; split_ifs <;> omega
    · simp only [w484146, hnb]; split_ifs <;> omega
  have hnum := w925231 ht w573381 (w221899 ht w573381 (v057790 ht w573381 hvb 2) hf)
    (w221899 ht w573381 (w221899 ht w573381 hvb w190741) (v381367 ht w573381 w559446 w190741 (c := -w824006)
             (by simp only [w484146, hnb]; split_ifs <;> omega)
      (by simp only [w484146, w446949]; split_ifs <;> omega))) (min_le_left _ _) (min_le_right _ _)
  have h1b : 1 + (u 0 + u 1) / u 3 = -u 2 / u 3 := by
    rw [eq_div_iff (w713276 3), add_mul, div_mul_cancel₀ _ (w713276 3)]; linear_combination hsum
  have w472625 : v (1 + (u 0 + u 1) / u 3) = 1 := by
    rw [h1b, v994837 w573381 ht (div_ne_zero (neg_ne_zero.mpr (w713276 2)) (w713276 3)),
      w960425 w573381 ht (w713276 2) (w713276 3), w417024, sub_self, zpow_zero]
  have hA : v (w057948 D δ q u) ≤ v t ^ (min (2 * (s - w875373 (v (u 3))) + (-w824006 + -w824006))
      (s - w875373 (v (u 3)) + -w535036 + -w824006)) := by
    unfold w057948
    simp only
    rw [map_div₀, map_pow, w472625, one_pow, div_one]
    push_cast at hnum
    exact hnum
  have hb := w221899 ht w573381 (w221899 ht w573381 (w221899 ht w573381 (w221899 ht w573381 (w221899 ht w573381 (v057790 ht w573381 (w837168 ht w573381 (w713276 0)) 2)
    (v057790 ht w573381 (w837168 ht w573381 (w713276 1)) 2)) (v057790 ht w573381 (w837168 ht w573381 (w713276 2)) 2))
    (v057790 ht w573381 (w837168 ht w573381 (w713276 3)) 2)) (v057790 ht w573381 hA 7)) (v057790 ht w573381 (w038499 ht w573381 (w713276 0)) 8)
  rw [← h2] at hb
  have hfin := w705004 w573381 ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => w178402 (fun i => w875373 (v (u i))) ?_ ?_ ?_⟩ <;> omega

end

end w881148

theorem w881148 : w913223 := by
  intro K F _ _ _ _ _ D u w871936 S q0 q hB hF0 hF w552858 d k w340607 w867565
  obtain ⟨v, hPl, ⟨t, ht⟩, hD, w512609, w351038⟩ := w340607
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  have e : w881148.w579524 D (S.δ d) (q d) v t :=
    { w473521 := hPl.1, ht := ht, hD := hD, hδ := fun g => (w512609 g).1, hq := fun g => (w512609 g).2,
      two := by
        rw [w881148.v994837 hPl.1 ht h2]
        have := hPl.2 2
        rw [map_ofNat] at this
        rw [this, zpow_zero] }
  set L := w083519 D (S.δ d) u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
    fun σ => v139093 D (S.δ d) (q d) (u ∘ σ) with w842274
  have hT : ∀ g ∈ w111896 400 L, w875373 (S.w d g) = w875373 (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1) := w351038
  have w161208 : ∀ i, u i ∈ L := by
    intro i
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))
  have hL2 : ∀ i j, u i + u j ∈ L := by
    intro i j
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))
  have w643367 : ∀ σ : Equiv.Perm (Fin 4), ∀ x ∈ v139093 D (S.δ d) (q d) (u ∘ σ), x ∈ L := by
    intro σ x hx
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨σ, by simp, hx⟩)
  have w511183 := w552858 v hPl ⟨t, ht⟩
  obtain ⟨w630743, -, hj1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v
      (u i))
  have w336201 : ∀ i, w875373 (v (u i)) = w875373 (v (u w630743)) ∨ w875373 (v (u w630743)) + 7 ≤ w875373 (v (u i)) := by
    intro i; have := w511183 i; simp only [v121985, n746359, hj1] at this; omega
  obtain ⟨w271445, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.w d
      (u i))
  unfold w733006 at w867565 ⊢
  split_ifs at w867565 ⊢ with hc
  · obtain ⟨-, hIs⟩ := hc.choose_spec
    set σ := hc.choose.1
    set E := hc.choose.2
    have hne' : ∀ i, (u ∘ σ) i ≠ 0 := fun i => w871936.ne _
    have hL' : ∀ i, (u ∘ σ) i ∈ L := fun i => w161208 _
    have hsum' : ∑ i, (u ∘ σ) i = 0 := (Equiv.sum_comp σ u).trans w871936.eq
    have w791923 : (u ∘ σ) 0 + (u ∘ σ) 1 ≠ 0 := w871936.off _ _ (σ.injective.ne (by decide))
    have w493860 : ∃ j, ∀ i, w875373 (v ((u ∘ σ) i)) = w875373 (v ((u ∘ σ) j)) ∨
        w875373 (v ((u ∘ σ) j)) + 7 ≤ w875373 (v ((u ∘ σ) i)) :=
      ⟨σ.symm w630743, fun i => by simp only [Function.comp, Equiv.apply_symm_apply]; exact w336201 (σ i)⟩
    have hX : (∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0 ≠ 0 := by
      intro h; apply w867565; simp only [v885041]; rw [h]; simp
    have key : 0 ≤ w875373 (S.w d ((∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0)) ∧
        (w875373 (S.w d ((∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0)) = 0 →
          ∀ i j, 7 ∣ w875373 (v ((u ∘ σ) i)) - w875373 (v ((u ∘ σ) j))) := by
      rcases hIs with ⟨hN, hE⟩ | ⟨-, ⟨hmax, hE⟩ | ⟨-, w304552, w078760, hE⟩⟩
      · rw [hE] at hX ⊢
        exact w881148.w634920 e hT _ hne' hsum' w791923 hL' (hL2 _ _) (w643367 σ _
            (by simp [v139093])) hN w493860 hX
      · rw [hE] at hX ⊢
        exact w881148.w704845 e hT _ hne' hL' (w643367 σ _ (by simp [v139093])) hmax w493860 hX
      · rw [hE] at hX ⊢
        exact w881148.w313308 e hT _ hne' hL' (w643367 σ _ (by simp [v139093])) w304552 w078760 w493860 hX
    have w247376 : w875373 (v885041 (S.w d) (u ∘ σ) E) =
        7 * w875373 (S.w d ((∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0)) := by
      unfold v885041; rw [w881148.w650837]; push_cast; ring
    rw [w247376]
    refine ⟨by omega, fun h0 i => ?_⟩
    have := key.2 (by omega) (σ.symm i) (σ.symm w271445)
    simp only [Function.comp, Equiv.apply_symm_apply] at this
    unfold v121985 n746359
    rw [hj0, (hT _ (w881148.w471959 (w161208 i))).1, (hT _ (w881148.w471959 (w161208 w271445))).1]
    exact this
  · exact absurd rfl w867565

end w439130.w559789
