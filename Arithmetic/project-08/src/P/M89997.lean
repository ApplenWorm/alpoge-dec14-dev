module

public import P.M05031

@[expose] public section

namespace w387988.w327140

open PowerSeries WeierstrassCurve

section Reduction

variable {K : Type} [Field K]

def w487342 (a : LaurentSeries K) (c : K) : Prop :=
  ∃ F : K⟦X⟧, HahnSeries.ofPowerSeries ℤ K F = a ∧ constantCoeff F = c

lemma w525603 : w487342 (0 : LaurentSeries K) 0 :=
  ⟨0, map_zero _, map_zero _⟩

lemma w938178 (n : ℕ) : w487342 (n : LaurentSeries K) (n : K) :=
  ⟨n, map_natCast _ n, map_natCast _ n⟩

lemma w487342.add {a b : LaurentSeries K} {c d : K} (ha : w487342 a c)
    (hb : w487342 b d) : w487342 (a + b) (c + d) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  obtain ⟨G, rfl, rfl⟩ := hb
  exact ⟨F + G, map_add _ _ _, map_add _ _ _⟩

lemma w487342.v480196 {a : LaurentSeries K} {c : K} (ha : w487342 a c) :
    w487342 (-a) (-c) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  exact ⟨-F, map_neg _ _, map_neg _ _⟩

lemma w487342.v121055 {a b : LaurentSeries K} {c d : K} (ha : w487342 a c)
    (hb : w487342 b d) : w487342 (a - b) (c - d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact ha.add hb.v480196

lemma w487342.mul {a b : LaurentSeries K} {c d : K} (ha : w487342 a c)
    (hb : w487342 b d) : w487342 (a * b) (c * d) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  obtain ⟨G, rfl, rfl⟩ := hb
  exact ⟨F * G, map_mul _ _ _, map_mul _ _ _⟩

lemma w487342.pow {a : LaurentSeries K} {c : K} (ha : w487342 a c) (n : ℕ) :
    w487342 (a ^ n) (c ^ n) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  exact ⟨F ^ n, map_pow _ _ _, map_pow _ _ _⟩

lemma w487342.v964276 {a b : LaurentSeries K} {c d : K} (ha : w487342 a c)
    (hb : w487342 b d) (hd : d ≠ 0) : w487342 (a / b) (c / d) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  obtain ⟨G, rfl, rfl⟩ := hb
  refine ⟨F * G⁻¹, ?_, by rw [map_mul, constantCoeff_inv, div_eq_mul_inv]⟩
  have h1 : HahnSeries.ofPowerSeries ℤ K G * HahnSeries.ofPowerSeries ℤ K G⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel G hd, map_one]
  rw [map_mul, div_eq_mul_inv, inv_eq_of_mul_eq_one_right h1]

lemma w487342.v633342 {a : LaurentSeries K} {c d : K} (hc : w487342 a c)
    (hd : w487342 a d) : c = d := by
  obtain ⟨F, rfl, rfl⟩ := hc
  obtain ⟨G, hG, rfl⟩ := hd
  rw [HahnSeries.ofPowerSeries_injective hG]

lemma w487342.v915263 {a : LaurentSeries K} {c : K} (h : w487342 a c)
    (hc : c ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact hc (w525603.v633342 h).symm

def w441913 (n : ℤ) (a : LaurentSeries K) : Prop :=
  (n : WithTop ℤ) ≤ a.orderTop

lemma w441913.add {n : ℤ} {a b : LaurentSeries K} (ha : w441913 n a)
    (hb : w441913 n b) : w441913 n (a + b) :=
  (le_min ha hb).trans HahnSeries.min_orderTop_le_orderTop_add

lemma w441913.v480196 {n : ℤ} {a : LaurentSeries K} (ha : w441913 n a) :
    w441913 n (-a) := by
  unfold w441913
  rwa [HahnSeries.orderTop_neg]

lemma w441913.v121055 {n : ℤ} {a b : LaurentSeries K} (ha : w441913 n a)
    (hb : w441913 n b) : w441913 n (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.v480196

lemma w441913.mul {n m : ℤ} {a b : LaurentSeries K} (ha : w441913 n a)
    (hb : w441913 m b) : w441913 (n + m) (a * b) := by
  unfold w441913
  rw [HahnSeries.orderTop_mul, WithTop.coe_add]
  exact add_le_add ha hb

lemma w441913.mono {n m : ℤ} {a : LaurentSeries K} (ha : w441913 n a)
    (h : m ≤ n) : w441913 m a :=
  (WithTop.coe_le_coe.2 h).trans ha

lemma w441913.v821012 {n m : ℤ} {a : LaurentSeries K}
    (ha : w441913 n a) (h : m < n) : a.coeff m = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.2 h).trans_le ha)

lemma w582673 {n m : ℤ} {a : LaurentSeries K} (h : a.coeff m ≠ 0)
    (hm : m < n) : ¬ w441913 n a :=
  fun ha => h (ha.v821012 hm)

lemma w588544 {n : ℤ} {a : LaurentSeries K} (ha : w441913 n a)
    (h : a.coeff n ≠ 0) : a.orderTop = n :=
  le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero h) ha

lemma w930402 {a : LaurentSeries K} (ha : a ≠ 0) :
    ∃ o : ℤ, a.orderTop = o :=
  ⟨a.order, (HahnSeries.order_eq_orderTop_of_ne_zero ha).symm⟩

lemma w767460 {a : LaurentSeries K} {o : ℤ} (h : a.orderTop = o) :
    a⁻¹.orderTop = ((-o : ℤ) : WithTop ℤ) := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨s, hs⟩ := w930402 (inv_ne_zero ha)
  have hm := HahnSeries.orderTop_mul a a⁻¹
  rw [mul_inv_cancel₀ ha, HahnSeries.orderTop_one, h, hs, ← WithTop.coe_add] at hm
  have hs' : o + s = 0 := by exact_mod_cast hm.symm
  rw [hs, WithTop.coe_inj]
  omega

lemma w487342.w193002 {a : LaurentSeries K} {c : K} (h : w487342 a c) :
    w441913 0 a := by
  obtain ⟨F, rfl, -⟩ := h
  refine HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_
  simp [PowerSeries.coeff_coe, WithTop.coe_lt_coe.1 hj]

lemma w068257 {a : LaurentSeries K} (h : w441913 0 a) :
    w487342 a (a.coeff 0) := by
  have w573381 : Valued.v a ≤ WithZero.exp (-(0 : ℤ)) :=
    (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K).2 fun n hn => h.v821012 hn
  rw [neg_zero, WithZero.exp_zero] at w573381
  obtain ⟨F, hF⟩ := (LaurentSeries.val_le_one_iff_eq_coe K a).1 w573381
  refine ⟨F, hF, ?_⟩
  rw [← hF, PowerSeries.coeff_coe]
  simp

lemma w487342.coeff {a : LaurentSeries K} {c : K} (h : w487342 a c) :
    a.coeff 0 = c :=
  (w068257 h.w193002).v633342 h

lemma w154421 {a : LaurentSeries K}
    (h : w441913 1 a) : w487342 a 0 := by
  have h0 := w068257 (h.mono zero_le_one)
  rwa [h.v821012 zero_lt_one] at h0

lemma w487342.w385421 {a : LaurentSeries K} (h : w487342 a 0) :
    w441913 1 a := by
  refine HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_
  have hj' : j < 1 := WithTop.coe_lt_coe.1 hj
  rcases lt_or_eq_of_le (show j ≤ 0 by omega) with hj0 | rfl
  · exact h.w193002.v821012 hj0
  · exact h.coeff

lemma w044874 {n d s : LaurentSeries K} {c e : K}
    (w057762 : w487342 n c) (hc : c ≠ 0) (w293067 : w487342 d 0) (hd : d ≠ 0)
    (w398963 : w487342 s e) : ¬ w441913 0 ((n / d) ^ 2 - s) := by
  obtain ⟨o, ho⟩ := w930402 hd
  have w122121 : 1 ≤ o := by
    have := w293067.w385421
    unfold w441913 at this
    rw [ho] at this
    exact_mod_cast this
  have hn : n.orderTop = ((0 : ℤ) : WithTop ℤ) :=
    w588544 w057762.w193002 (by rw [w057762.coeff]; exact hc)
  have hq : ((n / d) ^ 2).orderTop = ((-(2 * o) : ℤ) : WithTop ℤ) := by
    rw [sq, div_eq_mul_inv, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hn,
      w767460 ho, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj]
    ring
  have hcoeff : ((n / d) ^ 2 - s).coeff (-(2 * o)) ≠ 0 := by
    rw [HahnSeries.coeff_sub, w398963.w193002.v821012 (by omega), sub_zero]
    exact HahnSeries.coeff_orderTop_ne hq
  exact w582673 hcoeff (by omega)

end Reduction

section w816595

lemma w996557 {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) (x y : R) : V.toAffine.negY x y = -y := by
  obtain ⟨h1, -, h3⟩ := h
  simp only [Affine.negY, h1, h3]
  ring

lemma w059251 {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) (x₁ x₂ ℓ : R) :
    V.toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  obtain ⟨h1, h2, -⟩ := h
  simp only [Affine.addX, h1, h2]
  ring

lemma w145093 {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) (x₁ x₂ y₁ ℓ : R) :
    V.toAffine.addY x₁ x₂ y₁ ℓ = -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, h1, h2, h3]
  ring

lemma w409566 {F : Type} [Field F] [DecidableEq F] {V : WeierstrassCurve F}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ ≠ -y₂) :
    V.toAffine.slope x₁ x₂ y₁ y₂ = (3 * x₁ ^ 2 + V.a₄) / (2 * y₁) := by
  have hy' : y₁ ≠ V.toAffine.negY x₂ y₂ := by rwa [w996557 h]
  obtain ⟨h1, h2, h3⟩ := h
  rw [Affine.slope_of_Y_ne hx hy']
  simp only [Affine.negY, h1, h2, h3]
  congr 1 <;> ring

end w816595

end w387988.w327140
