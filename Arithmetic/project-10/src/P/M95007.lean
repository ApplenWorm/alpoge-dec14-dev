module

public import P.M20256
public import P.M02999

public section

namespace w387988

open WeierstrassCurve Polynomial w135497

open scoped Classical

section Frobenius

variable {p : ℕ} [Fact p.Prime]

private lemma w502889 {w043171 : WeierstrassCurve (ZMod p)} {x₀ y₀ : ZMod p}
    (h : w202531 w043171 x₀ y₀) (L : Type*) [Field L] [Algebra (ZMod p) L] :
    w202531 (w043171.baseChange L) (algebraMap (ZMod p) L x₀) (algebraMap (ZMod p) L y₀) := by
  have e := congrArg (algebraMap (ZMod p) L) h.eqn
  have w287158 := congrArg (algebraMap (ZMod p) L) h.dX
  have w738747 := congrArg (algebraMap (ZMod p) L) h.w492105
  simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at e w287158 w738747
  exact ⟨e, w287158, w738747⟩

private lemma w445655 {L : Type*} [Field L] [Algebra (ZMod p) L]
    {w043171 : WeierstrassCurve (ZMod p)} {x₀ y₀ : ZMod p} {α β : L} (σ : L →ₐ[ZMod p] L)
    (hσ : ∀ z, σ z = z ^ p) (Q : (w043171.baseChange L).toAffine.Point) :
    w615795 (algebraMap (ZMod p) L x₀) (algebraMap (ZMod p) L y₀) (σ α) (σ β)
        (Affine.Point.map (W' := w043171) σ Q) =
      w615795 (algebraMap (ZMod p) L x₀) (algebraMap (ZMod p) L y₀) α β Q ^ p := by
  rcases Q with _ | ⟨x, y, hn⟩
  · exact (one_pow p).symm
  · rw [Affine.Point.map_some]
    simp only [w615795, w051805]
    rw [← hσ, map_div₀]
    simp only [map_sub, map_mul, AlgHom.commutes]

private lemma w701649 {L : Type*} [Field L] [Algebra (ZMod p) L]
    {w043171 : WeierstrassCurve (ZMod p)} {x₀ y₀ : ZMod p} {α β : L} (h : w202531 w043171 x₀ y₀)
    (hsum : α + β = -(w043171.baseChange L).a₁)
    (w728137 : α * β = -((w043171.baseChange L).a₂ + 3 * algebraMap (ZMod p) L x₀)) (w713276 : α ≠ β)
    (σ : L →ₐ[ZMod p] L) (hσ : ∀ z, σ z = z ^ p) (ε : ℤ)
    (hε : (σ α = α ∧ σ β = β ∧ ε = 1) ∨ (σ α = β ∧ σ β = α ∧ ε = -1))
    (Q : (w043171.baseChange L).toAffine.Point) :
    (p : ℤ) • Q + (-ε) • Affine.Point.map (W' := w043171) σ Q = 0 := by
  have hL := w502889 h L
  apply w069800 hL w713276
  rw [w678943 hL hsum w728137, w350799 hL hsum w728137,
    w350799 hL hsum w728137, zpow_natCast]
  have hV := w717161 hL hsum w728137 Q
  have hm := w445655 (x₀ := x₀) (y₀ := y₀) (α := α) (β := β) σ hσ Q
  rcases hε with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
  · rw [h1, h2] at hm
    rw [hm, zpow_neg_one, mul_inv_cancel₀ (pow_ne_zero _ hV)]
  · rw [h1, h2, w082851, inv_eq_iff_eq_inv] at hm
    rw [hm, neg_neg, zpow_one, mul_inv_cancel₀ (pow_ne_zero _ hV)]

private lemma w390480 {L : Type*} [Field L] [Algebra (ZMod p) L]
    {w043171 : WeierstrassCurve (ZMod p)} {x₀ y₀ α₀ : ZMod p} (h : w202531 w043171 x₀ y₀)
    (hsum : α₀ + α₀ = -w043171.a₁) (w728137 : α₀ * α₀ = -(w043171.a₂ + 3 * x₀))
    (Q : (w043171.baseChange L).toAffine.Point) : (p : ℤ) • Q = 0 := by
  have hL := w502889 h L
  have hsum' : algebraMap (ZMod p) L α₀ + algebraMap (ZMod p) L α₀ = -(w043171.baseChange L).a₁ := by
    rw [← map_add, hsum, map_neg]; rfl
  have w689457 : algebraMap (ZMod p) L α₀ * algebraMap (ZMod p) L α₀ =
      -((w043171.baseChange L).a₂ + 3 * algebraMap (ZMod p) L x₀) := by
    rw [← map_mul, w728137, map_neg, map_add, map_mul, map_ofNat]; rfl
  have := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  apply w213889 hL hsum' w689457
  rw [w959725 hL hsum' w689457, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]

private lemma w708672 {K L : Type*} [Field K] [Field L] [Algebra (ZMod p) K]
    [Algebra (ZMod p) L] {w043171 : WeierstrassCurve (ZMod p)} (ι : K →ₐ[ZMod p] L)
    (φ : K →ₐ[ZMod p] K) (σ : L →ₐ[ZMod p] L) (hcomm : ι.comp φ = σ.comp ι) (a : ℤ)
    (hL : ∀ Q : (w043171.baseChange L).toAffine.Point,
      (p : ℤ) • Q + a • Affine.Point.map (W' := w043171) σ Q = 0)
    (P : (w043171.baseChange K).toAffine.Point) :
    (p : ℤ) • P + a • Affine.Point.map (W' := w043171) φ P = 0 := by
  apply Affine.Point.map_injective (W' := w043171) (f := ι)
  rw [map_zero, map_add, map_zsmul, map_zsmul, Affine.Point.map_map, hcomm,
    ← Affine.Point.map_map]
  exact hL _

private lemma w453300 {L : Type*} [Field L] [Algebra (ZMod p) L] {z : L}
    (hz : z ^ p = z) : ∃ a : ZMod p, algebraMap (ZMod p) L a = z := by
  by_contra w713276
  simp only [not_exists] at w713276
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hP : (X ^ p - X : L[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hp1
  have w795580 : (X ^ p - X : L[X]).natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq L hp1
  have hS : insert z (Finset.univ.image (algebraMap (ZMod p) L)) ⊆
      (X ^ p - X : L[X]).roots.toFinset := by
    intro w hw
    rw [Multiset.mem_toFinset, mem_roots hP, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hz
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hw
      rw [← map_pow, ZMod.pow_card]
  have hcard : (insert z (Finset.univ.image (algebraMap (ZMod p) L))).card = p + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _
      (algebraMap (ZMod p) L).injective, Finset.card_univ, ZMod.card]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact w713276
  have := (Finset.card_le_card hS).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  omega

end Frobenius

section Reduction

private theorem w989192 : ∀ a₁ a₂ a₃ a₄ a₆ : ZMod 2,
    (⟨a₁, a₂, a₃, a₄, a₆⟩ : WeierstrassCurve (ZMod 2)).Δ = 0 → ∃ x y : ZMod 2,
      y ^ 2 + a₁ * x * y + a₃ * y = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆ ∧
      a₁ * y = 3 * x ^ 2 + 2 * a₂ * x + a₄ ∧ 2 * y + a₁ * x + a₃ = 0 := by
  decide

private theorem w965298 : ∀ a₁ a₂ a₃ a₄ a₆ : ZMod 3,
    (⟨a₁, a₂, a₃, a₄, a₆⟩ : WeierstrassCurve (ZMod 3)).Δ = 0 → ∃ x y : ZMod 3,
      y ^ 2 + a₁ * x * y + a₃ * y = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆ ∧
      a₁ * y = 3 * x ^ 2 + 2 * a₂ * x + a₄ ∧ 2 * y + a₁ * x + a₃ = 0 := by
  decide

variable {F : Type*} [Field F]

private lemma w787470 (E : WeierstrassCurve F) {x₀ : F} (h2 : (2 : F) ≠ 0)
    (hf : 4 * x₀ ^ 3 + E.b₂ * x₀ ^ 2 + 2 * E.b₄ * x₀ + E.b₆ = 0)
    (hf' : 12 * x₀ ^ 2 + 2 * E.b₂ * x₀ + 2 * E.b₄ = 0) :
    w202531 E x₀ (-(E.a₁ * x₀ + E.a₃) / 2) := by
  set y₀ := -(E.a₁ * x₀ + E.a₃) / 2 with hy
  have hy2 : 2 * y₀ + E.a₁ * x₀ + E.a₃ = 0 := by rw [hy, mul_div_cancel₀ _ h2]; ring
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  rw [show E.b₂ = E.a₁ ^ 2 + 4 * E.a₂ from rfl, show E.b₄ = 2 * E.a₄ + E.a₁ * E.a₃ from rfl,
    show E.b₆ = E.a₃ ^ 2 + 4 * E.a₆ from rfl] at hf
  rw [show E.b₂ = E.a₁ ^ 2 + 4 * E.a₂ from rfl, show E.b₄ = 2 * E.a₄ + E.a₁ * E.a₃ from rfl] at hf'
  refine ⟨?_, ?_, hy2⟩
  · have : 4 * ((y₀ ^ 2 + E.a₁ * x₀ * y₀ + E.a₃ * y₀) -
        (x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆)) = 0 := by
      linear_combination -hf + (2 * y₀ + E.a₁ * x₀ + E.a₃) * hy2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h4)
  · have : 4 * (E.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * E.a₂ * x₀ + E.a₄)) = 0 := by
      linear_combination 2 * E.a₁ * hy2 - hf'
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h4)

private lemma w659966 (E : WeierstrassCurve F) (hΔ : E.Δ = 0) (hc : E.c₄ ≠ 0)
    {x₀ : F} (hx : x₀ * E.c₄ = 18 * E.b₆ - E.b₂ * E.b₄) :
    4 * x₀ ^ 3 + E.b₂ * x₀ ^ 2 + 2 * E.b₄ * x₀ + E.b₆ = 0 ∧
      12 * x₀ ^ 2 + 2 * E.b₂ * x₀ + 2 * E.b₄ = 0 := by
  have hD : -E.b₂ ^ 2 * E.b₈ - 8 * E.b₄ ^ 3 - 27 * E.b₆ ^ 2 + 9 * E.b₂ * E.b₄ * E.b₆ = 0 := hΔ
  have hrel := E.b_relation
  rw [show E.c₄ = E.b₂ ^ 2 - 24 * E.b₄ from rfl] at hc hx
  set N := 18 * E.b₆ - E.b₂ * E.b₄
  set c := E.b₂ ^ 2 - 24 * E.b₄
  set c₆ := -E.b₂ ^ 3 + 36 * E.b₂ * E.b₄ - 216 * E.b₆
  constructor
  · have : c ^ 3 * (4 * x₀ ^ 3 + E.b₂ * x₀ ^ 2 + 2 * E.b₄ * x₀ + E.b₆) = 0 := by
      linear_combination (4 * ((x₀ * c) ^ 2 + x₀ * c * N + N ^ 2) + E.b₂ * c * (x₀ * c + N) +
        2 * E.b₄ * c ^ 2) * hx + 4 * c₆ * hD + c₆ * E.b₂ ^ 2 * hrel
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 3 hc)
  · have : c ^ 2 * (12 * x₀ ^ 2 + 2 * E.b₂ * x₀ + 2 * E.b₄) = 0 := by
      linear_combination (12 * (x₀ * c + N) + 2 * E.b₂ * c) * hx - 144 * hD -
        36 * E.b₂ ^ 2 * hrel
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hc)

private lemma w385894 (E : WeierstrassCurve F) (hΔ : E.Δ = 0) (hc : E.c₄ = 0)
    (h1728 : (1728 : F) ≠ 0) {x₀ : F} (hx : 12 * x₀ = -E.b₂) :
    4 * x₀ ^ 3 + E.b₂ * x₀ ^ 2 + 2 * E.b₄ * x₀ + E.b₆ = 0 ∧
      12 * x₀ ^ 2 + 2 * E.b₂ * x₀ + 2 * E.b₄ = 0 := by
  have w833170 : E.c₆ = 0 := by
    have := E.c_relation
    rw [hΔ, hc] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination this)
  have w427025 : -E.b₂ ^ 3 + 36 * E.b₂ * E.b₄ - 216 * E.b₆ = 0 := w833170
  have w052456 : E.b₂ ^ 2 - 24 * E.b₄ = 0 := hc
  have w550075 : (144 : F) ≠ 0 := fun h0 => h1728 (by linear_combination 12 * h0)
  constructor
  · have : 1728 * (4 * x₀ ^ 3 + E.b₂ * x₀ ^ 2 + 2 * E.b₄ * x₀ + E.b₆) = 0 := by
      linear_combination (4 * ((12 * x₀) ^ 2 - 12 * x₀ * E.b₂ + E.b₂ ^ 2) +
        12 * E.b₂ * (12 * x₀ - E.b₂) + 288 * E.b₄) * hx - 8 * w427025
    exact (mul_eq_zero.1 this).resolve_left h1728
  · have : 144 * (12 * x₀ ^ 2 + 2 * E.b₂ * x₀ + 2 * E.b₄) = 0 := by
      linear_combination (12 * (12 * x₀ - E.b₂) + 24 * E.b₂) * hx - 12 * w052456
    exact (mul_eq_zero.1 this).resolve_left w550075

variable {p : ℕ} [Fact p.Prime]

private lemma w396569 {n : ℕ} (hn : n.Prime) (hp : p ≠ n) : (n : ZMod p) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
  exact fun hd => hp ((Nat.prime_dvd_prime_iff_eq Fact.out hn).1 hd)

private lemma w559991 (E : WeierstrassCurve (ZMod p)) (hΔ : E.Δ = 0) :
    ∃ x₀ y₀, w202531 E x₀ y₀ := by
  rcases eq_or_ne p 2 with rfl | hp2
  · obtain ⟨x, y, h1, h2, h3⟩ := w989192 E.a₁ E.a₂ E.a₃ E.a₄ E.a₆ hΔ
    exact ⟨x, y, h1, h2, h3⟩
  rcases eq_or_ne p 3 with rfl | hp3
  · obtain ⟨x, y, h1, h2, h3⟩ := w965298 E.a₁ E.a₂ E.a₃ E.a₄ E.a₆ hΔ
    exact ⟨x, y, h1, h2, h3⟩
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast w396569 Nat.prime_two hp2
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast w396569 Nat.prime_three hp3
  by_cases hc : E.c₄ = 0
  · have h12 : (12 : ZMod p) ≠ 0 := by
      rw [show (12 : ZMod p) = 2 * 2 * 3 by norm_num]
      exact mul_ne_zero (mul_ne_zero h2 h2) h3
    have h1728 : (1728 : ZMod p) ≠ 0 := by
      rw [show (1728 : ZMod p) = 12 * 12 * 12 by norm_num]
      exact mul_ne_zero (mul_ne_zero h12 h12) h12
    have hx : 12 * (-E.b₂ / 12) = -E.b₂ := mul_div_cancel₀ _ h12
    obtain ⟨hf, hf'⟩ := w385894 E hΔ hc h1728 hx
    exact ⟨_, _, w787470 E h2 hf hf'⟩
  · have hx : (18 * E.b₆ - E.b₂ * E.b₄) / E.c₄ * E.c₄ = 18 * E.b₆ - E.b₂ * E.b₄ :=
      div_mul_cancel₀ _ hc
    obtain ⟨hf, hf'⟩ := w659966 E hΔ hc hx
    exact ⟨_, _, w787470 E h2 hf hf'⟩

private lemma w006035 {E : WeierstrassCurve F} {x₀ y₀ : F}
    (h : w202531 E x₀ y₀) : E.c₄ = (E.a₁ ^ 2 + 4 * (E.a₂ + 3 * x₀)) ^ 2 := by
  show (E.a₁ ^ 2 + 4 * E.a₂) ^ 2 - 24 * (2 * E.a₄ + E.a₁ * E.a₃) = _
  linear_combination 48 * h.dX - 24 * E.a₁ * h.w492105

private lemma w000673 (W : WeierstrassCurve ℤ) {x₀ y₀ : ZMod p}
    (h : w202531 (W.map (Int.castRingHom (ZMod p))) x₀ y₀) :
    w083312 W p = ((Finset.univ.filter fun T : ZMod p =>
      T ^ 2 + (W.map (Int.castRingHom (ZMod p))).a₁ * T -
        ((W.map (Int.castRingHom (ZMod p))).a₂ + 3 * x₀) = 0).card : ℤ) - 1 := by
  set E := W.map (Int.castRingHom (ZMod p)) with hE
  set q : ZMod p → ZMod p := fun T => T ^ 2 + E.a₁ * T - (E.a₂ + 3 * x₀) with hq
  set g : ZMod p → ZMod p × ZMod p := fun T => (x₀ + q T, y₀ + T * q T) with hg
  have w181343 : (Finset.univ.filter fun z : ZMod p × ZMod p => E.toAffine.Equation z.1 z.2) =
      insert (x₀, y₀) ((Finset.univ.filter fun T => ¬q T = 0).image g) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image, Prod.mk.injEq, hg]
    constructor
    · intro hxy
      have hs := (w311203 h x y).1 hxy
      by_cases hx : x = x₀
      · left
        refine ⟨hx, ?_⟩
        have w573381 : (y - y₀) ^ 2 = 0 := by rw [hx, sub_self] at hs; linear_combination hs
        exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 w573381)
      · right
        have hu : x - x₀ ≠ 0 := sub_ne_zero.2 hx
        have hT : (y - y₀) / (x - x₀) * (x - x₀) = y - y₀ := div_mul_cancel₀ _ hu
        have w423175 : q ((y - y₀) / (x - x₀)) * (x - x₀) ^ 2 = (x - x₀) * (x - x₀) ^ 2 := by
          simp only [hq]
          linear_combination
            ((y - y₀) / (x - x₀) * (x - x₀) + (y - y₀) + E.a₁ * (x - x₀)) * hT + hs
        have w679150 : q ((y - y₀) / (x - x₀)) = x - x₀ :=
          mul_right_cancel₀ (pow_ne_zero 2 hu) w423175
        refine ⟨(y - y₀) / (x - x₀), by rw [w679150]; exact hu, by rw [w679150]; ring, ?_⟩
        rw [w679150, hT]
        ring
    · rintro (⟨rfl, rfl⟩ | ⟨T, -, rfl, rfl⟩)
      · rw [Affine.equation_iff]
        exact h.eqn
      · rw [w311203 h]
        simp only [hq]
        ring
  have hnot : (x₀, y₀) ∉ (Finset.univ.filter fun T => ¬q T = 0).image g := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, hg,
      not_exists, not_and]
    intro T hT h1 _
    exact hT (by linear_combination h1)
  have hinj : Set.InjOn g (Finset.univ.filter fun T => ¬q T = 0) := by
    intro T₁ hT₁ T₂ _ h12
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hT₁
    simp only [hg, Prod.mk.injEq] at h12
    have e1 : q T₁ = q T₂ := by linear_combination h12.1
    have e2 : (T₁ - T₂) * q T₁ = 0 := by linear_combination h12.2 - T₂ * e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_right hT₁)
  have w725415 : Nat.card {z : ZMod p × ZMod p // E.toAffine.Equation z.1 z.2} =
      (Finset.univ.filter fun T => ¬q T = 0).card + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, w181343, Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injOn hinj]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod p))) (fun T => q T = 0)
  rw [Finset.card_univ, ZMod.card] at hsplit
  show (p : ℤ) - (Nat.card {z : ZMod p × ZMod p // E.toAffine.Equation z.1 z.2} : ℤ) =
    ((Finset.univ.filter fun T => q T = 0).card : ℤ) - 1
  rw [w725415]
  push_cast
  omega

end Reduction

theorem w319085 : w665681 := by
  intro W p _ hΔ
  set E := W.map (Int.castRingHom (ZMod p)) with hE
  have w788560 : E.Δ = 0 := by
    rw [hE, map_Δ]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hΔ
  have w148024 : (p : ℤ) ∣ W.c₄ ↔ E.c₄ = 0 := by
    rw [hE, map_c₄]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).symm
  obtain ⟨x₀, y₀, h⟩ := w559991 E w788560
  have w592256 := w000673 W h
  have hdisc := w006035 h
  suffices key : w083312 W p ^ 2 = (if (p : ℤ) ∣ W.c₄ then 0 else 1) ∧
      ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K), (∀ z, φ z = z ^ p) →
        ∀ P : (E.baseChange K).toAffine.Point,
          (p : ℤ) • P + (-w083312 W p) • Affine.Point.map (W' := E) φ P = 0 by
    refine ⟨key.1, fun K _ _ φ hφ P => ?_⟩
    simp only [w552107, zero_smul, add_zero]
    exact key.2 K φ hφ P
  by_cases w432456 : ∃ α₀ : ZMod p, α₀ ^ 2 + E.a₁ * α₀ - (E.a₂ + 3 * x₀) = 0
  · obtain ⟨α₀, hα₀⟩ := w432456
    have w780468 : (Finset.univ.filter fun T : ZMod p => T ^ 2 + E.a₁ * T - (E.a₂ + 3 * x₀) = 0) =
        {α₀, -E.a₁ - α₀} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hT
        have hm : (T - α₀) * (T - (-E.a₁ - α₀)) = 0 := by linear_combination hT - hα₀
        rcases mul_eq_zero.1 hm with h1 | h1
        · exact .inl (sub_eq_zero.1 h1)
        · exact .inr (sub_eq_zero.1 h1)
      · rintro (rfl | rfl)
        · exact hα₀
        · linear_combination hα₀
    have hd : E.a₁ ^ 2 + 4 * (E.a₂ + 3 * x₀) = (α₀ - (-E.a₁ - α₀)) ^ 2 := by
      linear_combination (-4) * hα₀
    rw [w780468] at w592256
    by_cases hαβ : α₀ = -E.a₁ - α₀
    · have w627932 : w083312 W p = 0 := by
        rw [w592256, ← hαβ, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
          Finset.card_singleton]
        norm_num
      have w159711 : E.c₄ = 0 := by rw [hdisc, hd, ← hαβ, sub_self]; ring
      refine ⟨by rw [w627932]; simp [w148024.2 w159711], fun K _ _ φ _ P => ?_⟩
      rw [w627932, neg_zero, zero_smul, add_zero]
      exact w390480 (α₀ := α₀) h (by linear_combination hαβ)
        (by linear_combination -hα₀ + α₀ * hαβ) P
    · have w177318 : w083312 W p = 1 := by rw [w592256, Finset.card_pair hαβ]; norm_num
      have w159711 : E.c₄ ≠ 0 := by
        rw [hdisc, hd]
        exact pow_ne_zero _ (pow_ne_zero _ (sub_ne_zero.2 hαβ))
      have hn : ¬(p : ℤ) ∣ W.c₄ := fun hd' => w159711 (w148024.1 hd')
      refine ⟨by rw [w177318]; simp [hn], fun K _ _ φ hφ P => ?_⟩
      rw [w177318]
      have hsum : algebraMap (ZMod p) K α₀ + algebraMap (ZMod p) K (-E.a₁ - α₀) =
          -(E.baseChange K).a₁ := by
        rw [← map_add, show α₀ + (-E.a₁ - α₀) = -E.a₁ by ring, map_neg]
        rfl
      have w728137 : algebraMap (ZMod p) K α₀ * algebraMap (ZMod p) K (-E.a₁ - α₀) =
          -((E.baseChange K).a₂ + 3 * algebraMap (ZMod p) K x₀) := by
        rw [← map_mul, show α₀ * (-E.a₁ - α₀) = -(E.a₂ + 3 * x₀) by linear_combination -hα₀,
          map_neg, map_add, map_mul, map_ofNat]
        rfl
      exact w701649 h hsum                  w728137 (fun he => hαβ ((algebraMap (ZMod p) K).injective he)) φ hφ 1
        (.inl ⟨AlgHom.commutes _ _, AlgHom.commutes _ _, rfl⟩) P
  · have hnone : (Finset.univ.filter fun T : ZMod p =>
        T ^ 2 + E.a₁ * T - (E.a₂ + 3 * x₀) = 0) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun T _ hT => w432456 ⟨T, hT⟩
    have w040971 : w083312 W p = -1 := by rw [w592256, hnone, Finset.card_empty]; norm_num
    have w014420 : E.a₁ ^ 2 + 4 * (E.a₂ + 3 * x₀) ≠ 0 := by
      intro h0
      apply w432456
      by_cases h2 : (2 : ZMod p) = 0
      · have hp : p = 2 := (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
          ((CharP.cast_eq_zero_iff (ZMod p) p 2).1 (by exact_mod_cast h2))
        have w350689 : E.a₁ ^ 2 = 0 := by linear_combination h0 - 2 * (E.a₂ + 3 * x₀) * h2
        have ha : E.a₁ = 0 := pow_eq_zero_iff two_ne_zero |>.1 w350689
        have hcc : (E.a₂ + 3 * x₀) ^ 2 = E.a₂ + 3 * x₀ :=
          (congrArg (fun n : ℕ => (E.a₂ + 3 * x₀) ^ n) hp.symm).trans (ZMod.pow_card _)
        exact ⟨E.a₂ + 3 * x₀, by rw [ha]; linear_combination hcc⟩
      · refine ⟨-E.a₁ / 2, ?_⟩
        have ht : 2 * (-E.a₁ / 2) = -E.a₁ := mul_div_cancel₀ _ h2
        have h4 : (4 : ZMod p) ≠ 0 := by
          rw [show (4 : ZMod p) = 2 * 2 by norm_num]
          exact mul_ne_zero h2 h2
        have : 4 * ((-E.a₁ / 2) ^ 2 + E.a₁ * (-E.a₁ / 2) - (E.a₂ + 3 * x₀)) = 0 := by
          linear_combination (2 * (-E.a₁ / 2) + E.a₁) * ht - h0
        exact (mul_eq_zero.1 this).resolve_left h4
    have w159711 : E.c₄ ≠ 0 := by rw [hdisc]; exact pow_ne_zero _ w014420
    have hn : ¬(p : ℤ) ∣ W.c₄ := fun hd' => w159711 (w148024.1 hd')
    refine ⟨by rw [w040971]; simp [hn], fun K _ _ φ hφ P => ?_⟩
    rw [w040971]
    let σ : AlgebraicClosure K →ₐ[ZMod p] AlgebraicClosure K :=
      FiniteField.frobeniusAlgHom (ZMod p) (AlgebraicClosure K)
    have hσ : ∀ z, σ z = z ^ p := fun z => by
      simp only [σ, FiniteField.frobeniusAlgHom_apply, ZMod.card]
    let ι : K →ₐ[ZMod p] AlgebraicClosure K := IsScalarTower.toAlgHom (ZMod p) K _
    have hcomm : ι.comp φ = σ.comp ι := by
      ext z
      simp only [AlgHom.comp_apply, hφ, hσ, map_pow]
    obtain ⟨a₁, ha₁⟩ : ∃ a, a = algebraMap (ZMod p) (AlgebraicClosure K) E.a₁ := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = algebraMap (ZMod p) (AlgebraicClosure K) (E.a₂ + 3 * x₀) :=
      ⟨_, rfl⟩
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (X ^ 2 + C a₁ * X - C c : (AlgebraicClosure K)[X])
      (by rw [show (X ^ 2 + C a₁ * X - C c : (AlgebraicClosure K)[X]).degree = 2 by
            compute_degree!]; norm_num)
    have hα' : α ^ 2 + a₁ * α - c = 0 := by simpa using hα.eq_zero
    have w634888 : σ a₁ = a₁ := by rw [ha₁, AlgHom.commutes]
    have w617200 : σ c = c := by rw [hc, AlgHom.commutes]
    have hsum : α + (-a₁ - α) = -(E.baseChange (AlgebraicClosure K)).a₁ := by
      rw [ha₁]; ring_nf; rfl
    have w728137 : α * (-a₁ - α) =
        -((E.baseChange (AlgebraicClosure K)).a₂ + 3 * algebraMap (ZMod p) _ x₀) := by
      have hc' : c = (E.baseChange (AlgebraicClosure K)).a₂ + 3 * algebraMap (ZMod p) _ x₀ := by
        rw [hc, map_add, map_mul, map_ofNat]
        rfl
      rw [← hc']
      linear_combination -hα'
    have w713276 : α ≠ -a₁ - α := by
      intro he
      apply w014420
      apply (algebraMap (ZMod p) (AlgebraicClosure K)).injective
      rw [map_zero, map_add, map_pow, map_mul, map_ofNat, ← ha₁, ← hc]
      linear_combination -4 * hα' + (α - (-a₁ - α)) * he
    have w979449 : (σ α - α) * (σ α - (-a₁ - α)) = 0 := by
      have := congrArg σ hα'
      rw [map_zero, map_sub, map_add, map_mul, map_pow, w634888, w617200] at this
      linear_combination this - hα'
    rcases mul_eq_zero.1 w979449 with h1 | h1
    · exfalso
      have hfix : α ^ p = α := by rw [← hσ]; exact sub_eq_zero.1 h1
      obtain ⟨a, rfl⟩ := w453300 hfix
      apply w432456
      refine ⟨a, (algebraMap (ZMod p) (AlgebraicClosure K)).injective ?_⟩
      rw [map_zero, map_sub, map_add (algebraMap _ _) (a ^ 2), map_mul, map_pow, ← ha₁, ← hc]
      exact hα'
    · have w860464 : σ α = -a₁ - α := sub_eq_zero.1 h1
      have h2' : σ (-a₁ - α) = α := by rw [map_sub, map_neg, w634888, w860464]; ring
      exact w708672 ι φ σ hcomm _
        (w701649 h hsum w728137 w713276 σ hσ (-1) (.inr ⟨w860464, h2', rfl⟩)) P

end w387988
