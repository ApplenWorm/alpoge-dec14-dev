module
public import P.M74964

@[expose] public section

namespace w387988.w224247

open Polynomial IsDedekindDomain NumberField IsLocalRing

variable {F : Type*} [Field F]

private lemma w082871 [Finite F] (h2 : (2 : F) = 0) (a : F) :
    ∃ t : F, t ^ 2 = a := by
  have hinj : Function.Injective fun t : F => t ^ 2 := fun s t hst => by
    have h : (s - t) ^ 2 = 0 := by
      linear_combination (exp := 1) (hst : s ^ 2 = t ^ 2) + (t ^ 2 - s * t) * h2
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
  exact Finite.injective_iff_surjective.mp hinj a

private lemma w561685 [Finite F] (h3 : (3 : F) = 0) (a : F) :
    ∃ t : F, t ^ 3 = a := by
  have hinj : Function.Injective fun t : F => t ^ 3 := fun s t hst => by
    have h : (s - t) ^ 3 = 0 := by
      linear_combination (exp := 1) (hst : s ^ 3 = t ^ 3) - s * t * (s - t) * h3
    exact sub_eq_zero.mp (pow_eq_zero_iff three_ne_zero |>.mp h)
  exact Finite.injective_iff_surjective.mp hinj a

private lemma w484960 [Finite F] (V : WeierstrassCurve F) (h2 : (2 : F) ≠ 0)
    (hΔ : V.Δ = 0) : ∃ x : F, 4 * x ^ 3 + V.b₂ * x ^ 2 + 2 * V.b₄ * x + V.b₆ = 0 ∧
      12 * x ^ 2 + 2 * V.b₂ * x + 2 * V.b₄ = 0 := by
  have hD : -V.b₂ ^ 2 * V.b₈ - 8 * V.b₄ ^ 3 - 27 * V.b₆ ^ 2 + 9 * V.b₂ * V.b₄ * V.b₆ = 0 := hΔ
  have hrel := V.b_relation
  by_cases hc : V.b₂ ^ 2 - 24 * V.b₄ = 0
  · by_cases h3 : (3 : F) = 0
    · have hb₂ : V.b₂ = 0 :=
        pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination hc + 8 * V.b₄ * h3)
      have w207071 : V.b₄ = 0 := pow_eq_zero_iff three_ne_zero |>.mp (by
        linear_combination hD + (V.b₂ * V.b₈ - 9 * V.b₄ * V.b₆) * hb₂ +
          (3 * V.b₄ ^ 3 + 9 * V.b₆ ^ 2) * h3)
      obtain ⟨x, hx⟩ := w561685 h3 (-V.b₆)
      exact ⟨x, by linear_combination 4 * hx + x ^ 2 * hb₂ + 2 * x * w207071 - V.b₆ * h3,
        by linear_combination 4 * x ^ 2 * h3 + 2 * x * hb₂ + 2 * w207071⟩
    · have h12 : (12 : F) ≠ 0 := by
        rw [show (12 : F) = 2 * 2 * 3 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h3
      have w469168 : (216 : F) ≠ 0 := by
        rw [show (216 : F) = 12 * 2 * 3 * 3 by norm_num]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero h12 h2) h3) h3
      have w857313 : -V.b₂ ^ 3 + 36 * V.b₂ * V.b₄ - 216 * V.b₆ = 0 := by
        have h := V.c_relation
        rw [hΔ, show V.c₄ = V.b₂ ^ 2 - 24 * V.b₄ from rfl, hc] at h
        exact pow_eq_zero_iff two_ne_zero |>.mp (show V.c₆ ^ 2 = 0 by linear_combination h)
      obtain ⟨x, hx⟩ : ∃ x : F, 12 * x = -V.b₂ := ⟨-V.b₂ / 12, mul_div_cancel₀ _ h12⟩
      refine ⟨x, (mul_eq_zero.mp ?_).resolve_left w469168, (mul_eq_zero.mp ?_).resolve_left h12⟩
      · linear_combination (72 * x ^ 2 + 12 * V.b₂ * x - V.b₂ ^ 2 + 36 * V.b₄) * hx - w857313
      · linear_combination (12 * x + V.b₂) * hx - hc
  · obtain ⟨x, hx⟩ : ∃ x : F, x * (V.b₂ ^ 2 - 24 * V.b₄) = 18 * V.b₆ - V.b₂ * V.b₄ :=
      ⟨_, div_mul_cancel₀ _ hc⟩
    refine ⟨x, (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 3 hc),
      (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hc)⟩
    · linear_combination (4 * ((x * (V.b₂ ^ 2 - 24 * V.b₄)) ^ 2 + x * (V.b₂ ^ 2 - 24 * V.b₄) *
        (18 * V.b₆ - V.b₂ * V.b₄) + (18 * V.b₆ - V.b₂ * V.b₄) ^ 2) + V.b₂ * (V.b₂ ^ 2 - 24 * V.b₄) *
        (x * (V.b₂ ^ 2 - 24 * V.b₄) + 18 * V.b₆ - V.b₂ * V.b₄) +
        2 * V.b₄ * (V.b₂ ^ 2 - 24 * V.b₄) ^ 2) * hx +
        4 * (-V.b₂ ^ 3 + 36 * V.b₂ * V.b₄ - 216 * V.b₆) * hD +
        (-V.b₂ ^ 3 + 36 * V.b₂ * V.b₄ - 216 * V.b₆) * V.b₂ ^ 2 * hrel
    · linear_combination (12 * (x * (V.b₂ ^ 2 - 24 * V.b₄) + 18 * V.b₆ - V.b₂ * V.b₄) +
        2 * V.b₂ * (V.b₂ ^ 2 - 24 * V.b₄)) * hx - 144 * hD - 36 * V.b₂ ^ 2 * hrel

private def w202531 (V : WeierstrassCurve F) (x y : F) : Prop :=
  (y ^ 2 + V.a₁ * x * y + V.a₃ * y = x ^ 3 + V.a₂ * x ^ 2 + V.a₄ * x + V.a₆) ∧
    2 * y + V.a₁ * x + V.a₃ = 0 ∧ V.a₁ * y = 3 * x ^ 2 + 2 * V.a₂ * x + V.a₄

private lemma w763405 [Finite F] (V : WeierstrassCurve F)
    (h2 : (2 : F) = 0) (hΔ : V.Δ = 0) : ∃ x y : F, w202531 V x y := by
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := V
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈] at hΔ
  simp only [w202531]
  by_cases ha₁ : a₁ = 0
  · subst ha₁
    have ha₃ : a₃ = 0 := pow_eq_zero_iff four_ne_zero |>.mp (by
      linear_combination hΔ + (
        8*a₂^3*a₃^2 + 32*a₂^3*a₆ - 8*a₂^2*a₄^2 - 36*a₂*a₃^2*a₄ - 144*a₂*a₄*a₆ + 14*a₃^4 + 108*a₃^2*a₆
        + 32*a₄^3 + 216*a₆^2) * h2)
    subst ha₃
    obtain ⟨x, hx⟩ := w082871 h2 a₄
    obtain ⟨y, hy⟩ := w082871 h2 (x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆)
    exact ⟨x, y, by linear_combination hy, by linear_combination y * h2,
      by linear_combination -3 * hx - (2 * a₄ + a₂ * x) * h2⟩
  · obtain ⟨x, rfl⟩ : ∃ x, a₃ = a₁ * x := ⟨a₃ / a₁, by field_simp⟩
    obtain ⟨y, rfl⟩ : ∃ y, a₄ = a₁ * y - x ^ 2 := ⟨(a₄ + x ^ 2) / a₁, by field_simp; ring⟩
    refine ⟨x, y, ?_, by linear_combination (y + a₁ * x) * h2,
      by linear_combination -(x ^ 2 + a₂ * x) * h2⟩
    rw [← sub_eq_zero, ← mul_eq_zero_iff_left (pow_ne_zero 6 ha₁)]
    linear_combination hΔ - 2 * (
        2*a₁^5*a₂*x*y - 8*a₁^5*x^2*y - 2*a₁^4*a₂^2*x^2 - 3*a₁^4*a₂*a₆ + 7*a₁^4*a₂*x^3 + 2*a₁^4*a₂*y^2
        + 9*a₁^4*a₆*x + a₁^4*x^4 - 24*a₁^4*x*y^2 + 4*a₁^3*a₂^2*x*y + 14*a₁^3*a₂*x^2*y + 18*a₁^3*a₆*y
        + 48*a₁^3*x^3*y - 16*a₁^3*y^3 - 4*a₁^2*a₂^3*x^2 - 12*a₁^2*a₂^2*a₆ - 4*a₁^2*a₂^2*x^3
        + 4*a₁^2*a₂^2*y^2 + 36*a₁^2*a₂*a₆*x - 16*a₁^2*a₂*x^4 - 72*a₁^2*a₆*x^2 - 24*a₁^2*x^5
        + 48*a₁^2*x^2*y^2 - 8*a₁*a₂^2*x^2*y + 72*a₁*a₂*a₆*y - 48*a₁*x^4*y - 16*a₂^3*a₆ + 4*a₂^2*x^4
        - 72*a₂*a₆*x^2 - 108*a₆^2 + 16*x^6) * h2

private lemma w559991 [Finite F] (V : WeierstrassCurve F) (hΔ : V.Δ = 0) :
    ∃ x y : F, w202531 V x y := by
  by_cases h2 : (2 : F) = 0
  · exact w763405 V h2 hΔ
  obtain ⟨x, hψ, hψ'⟩ := w484960 V h2 hΔ
  obtain ⟨y, hy⟩ : ∃ y : F, 2 * y = -(V.a₁ * x + V.a₃) := ⟨_, mul_div_cancel₀ _ h2⟩
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hψ hψ'
  refine ⟨x, y, ?_, by linear_combination hy, ?_⟩
  · rw [← sub_eq_zero, ← mul_eq_zero_iff_left h4]
    linear_combination (2 * y + V.a₁ * x + V.a₃) * hy - hψ
  · rw [← sub_eq_zero, ← mul_eq_zero_iff_left h4]
    linear_combination 2 * V.a₁ * hy - hψ'

private lemma w006035 {V : WeierstrassCurve F} {x₀ y₀ : F}
    (h : w202531 V x₀ y₀) : V.c₄ = (V.a₁ ^ 2 + 4 * (V.a₂ + 3 * x₀)) ^ 2 ∧
      54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄ = (V.a₂ + 3 * x₀) * V.c₄ := by
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := V
  obtain ⟨e₀, e₁, e₂⟩ := h
  dsimp only at e₀ e₁ e₂ ⊢
  obtain rfl : a₃ = -2 * y₀ - a₁ * x₀ := by linear_combination e₁
  obtain rfl : a₄ = a₁ * y₀ - 3 * x₀ ^ 2 - 2 * a₂ * x₀ := by linear_combination -e₂
  obtain rfl : a₆ = y₀ ^ 2 + a₁ * x₀ * y₀ + (-2 * y₀ - a₁ * x₀) * y₀ - x₀ ^ 3 - a₂ * x₀ ^ 2 -
      (a₁ * y₀ - 3 * x₀ ^ 2 - 2 * a₂ * x₀) * x₀ := by linear_combination -e₀
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  constructor <;> ring

private def w383177 {V : WeierstrassCurve F} {x₀ y₀ : F} (h : w202531 V x₀ y₀) :
    {z : F × F // V.toAffine.Equation z.1 z.2} ≃
      {z : F × F // z.2 ^ 2 + V.a₁ * z.1 * z.2 = z.1 ^ 3 + (V.a₂ + 3 * x₀) * z.1 ^ 2} :=
  (Equiv.subtypeEquiv (Equiv.addRight (x₀, y₀)) fun z => by
    obtain ⟨e₀, e₁, e₂⟩ := h
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add]
    constructor <;> intro h
    · linear_combination h + z.2 * e₁ + z.1 * e₂ + e₀
    · linear_combination h - z.2 * e₁ - z.1 * e₂ - e₀).symm

open scoped Classical in
private noncomputable def w199391 (a A : F) :
    {z : F × F // z.2 ^ 2 + a * z.1 * z.2 = z.1 ^ 3 + A * z.1 ^ 2} ≃
      Option {t : F // ¬t ^ 2 + a * t - A = 0} where
  toFun z := if hz : z.1.1 = 0 then none else some ⟨z.1.2 / z.1.1, by
    have h : (z.1.2 / z.1.1) ^ 2 + a * (z.1.2 / z.1.1) - A = z.1.1 := by
      field_simp; linear_combination z.2
    rwa [h]⟩
  invFun o := o.elim ⟨(0, 0), by ring⟩ fun t =>
    ⟨(t.1 ^ 2 + a * t.1 - A, t.1 * (t.1 ^ 2 + a * t.1 - A)), by ring⟩
  left_inv := by
    rintro ⟨⟨u, v⟩, huv⟩
    by_cases hu : u = 0
    · subst hu
      have w573381 : v = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination huv)
      subst w573381
      simp
    · have h : (v / u) ^ 2 + a * (v / u) - A = u := by field_simp; linear_combination huv
      dsimp only
      simp only [hu, ↓reduceDIte, Option.elim_some]
      ext
      · exact h
      · dsimp only
        rw [h]
        field_simp
  right_inv := by
    rintro (_ | ⟨t, ht⟩)
    · simp
    · dsimp only
      simp only [Option.elim_some, ht, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq]
      exact mul_div_cancel_right₀ t fun h => ht (by linear_combination h)

private lemma w985754 [Finite F] {a A : F} (hd : a ^ 2 + 4 * A = 0) :
    Nat.card {t : F // t ^ 2 + a * t - A = 0} = 1 := by
  obtain ⟨s, hs⟩ : ∃ s : F, s ^ 2 + a * s - A = 0 := by
    by_cases h2 : (2 : F) = 0
    · obtain ⟨s, hs⟩ := w082871 h2 A
      have ha : a = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination hd - 2 * A * h2)
      exact ⟨s, by rw [ha]; linear_combination hs⟩
    · obtain ⟨s, hs⟩ : ∃ s : F, 2 * s = -a := ⟨_, mul_div_cancel₀ _ h2⟩
      have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
      refine ⟨s, (mul_eq_zero.mp ?_).resolve_left h4⟩
      linear_combination (2 * s + a) * hs - hd
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨s, hs⟩, fun ⟨t, ht⟩ => Subtype.ext ?_⟩
  by_contra w713276
  have hσ : t + s + a = 0 := (mul_eq_zero.mp (show (t - s) * (t + s + a) = 0 by
    linear_combination ht - hs)).resolve_left (sub_ne_zero.mpr w713276)
  exact w713276 (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by
    linear_combination 4 * ht + hd - (3 * t - s + a) * hσ)))

private lemma w490585 {a A s : F} (hd : a ^ 2 + 4 * A ≠ 0)
    (hs : s ^ 2 + a * s - A = 0) : Nat.card {t : F // t ^ 2 + a * t - A = 0} = 2 := by
  have w713276 : s ≠ -a - s := fun h => hd (by linear_combination (2 * s + a) * h - 4 * hs)
  rw [Nat.card_eq_two_iff]
  refine ⟨⟨s, hs⟩, ⟨-a - s, by linear_combination hs⟩, fun h => w713276 (congrArg Subtype.val h), ?_⟩
  ext ⟨r, hr⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq, Set.mem_univ,
    iff_true]
  rcases mul_eq_zero.mp (show (r - s) * (r - (-a - s)) = 0 by linear_combination hr - hs) with
    h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

private lemma w188372 {c a A P : F} (hc : c ≠ 0) (hP : P = A * c) :
    (C c * X ^ 2 + C (a * c) * X - C P).Splits ↔ ∃ t : F, t ^ 2 + a * t - A = 0 := by
  have w795580 : (C c * X ^ 2 + C (a * c) * X - C P).degree = 2 := by
    rw [sub_eq_add_neg, ← C_neg, degree_quadratic hc]
  have heval : ∀ t, (C c * X ^ 2 + C (a * c) * X - C P).eval t = c * (t ^ 2 + a * t - A) := by
    intro t; simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, hP]; ring
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h.exists_eval_eq_zero (by rw [w795580]; decide)
    exact ⟨t, (mul_eq_zero.mp ((heval t).symm.trans ht)).resolve_left hc⟩
  · rintro ⟨t, ht⟩
    exact Splits.of_degree_eq_two w795580 (by rw [heval, ht, mul_zero])

open scoped Classical in
theorem w039555 {F : Type*} [Field F] [Fintype F] (V : WeierstrassCurve F)
    (hV : V.Δ = 0) :
    (Nat.card {z : F × F // V.toAffine.Equation z.1 z.2} : ℤ) = Fintype.card F -
      if V.c₄ = 0 then 0 else if (C V.c₄ * X ^ 2 + C (V.a₁ * V.c₄) * X -
        C (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄)).Splits then 1 else -1 := by
  obtain ⟨x₀, y₀, h⟩ := w559991 V hV
  obtain ⟨hc₄, hP⟩ := w006035 h
  have hsum : Nat.card {t : F // t ^ 2 + V.a₁ * t - (V.a₂ + 3 * x₀) = 0} +
      Nat.card {t : F // ¬t ^ 2 + V.a₁ * t - (V.a₂ + 3 * x₀) = 0} = Fintype.card F := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl _), Nat.card_eq_fintype_card]
  rw [Nat.card_congr ((w383177 h).trans (w199391 _ _)), Finite.card_option]
  split_ifs with h0 hs
  · have hd : V.a₁ ^ 2 + 4 * (V.a₂ + 3 * x₀) = 0 := pow_eq_zero_iff two_ne_zero |>.mp (hc₄ ▸ h0)
    have := w985754 hd
    omega
  · have hd : V.a₁ ^ 2 + 4 * (V.a₂ + 3 * x₀) ≠ 0 := fun hd => h0 (by rw [hc₄, hd]; ring)
    obtain ⟨s, hs'⟩ := (w188372 h0 hP).mp hs
    have := w490585 hd hs'
    omega
  · have : Nat.card {t : F // t ^ 2 + V.a₁ * t - (V.a₂ + 3 * x₀) = 0} = 0 := by
      rw [Nat.card_eq_zero]
      exact Or.inl ⟨fun t => hs ((w188372 h0 hP).mpr ⟨t.1, t.2⟩)⟩
    omega

end w387988.w224247
