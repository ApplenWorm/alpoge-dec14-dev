module
public import P.M31420

@[expose] public section

namespace w387988
namespace w179091
open IsDedekindDomain NumberField WeierstrassCurve Module
open scoped Classical

private theorem w735473 {K : Type} [Field K] (W : WeierstrassCurve K)
    (P : W.toAffine.Point) (hP : P ≠ 0) (h2 : 2 • P ≠ 0) :
    w526547 W (P.xRep 0) * (2 • P).xRep 0 =
      P.xRep 0 ^ 4 - W.b₄ * P.xRep 0 ^ 2 - 2 * W.b₆ * P.xRep 0 - W.b₈ := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hP
  · have hy : y ≠ W.toAffine.negY x y := fun hy =>
      h2 (by rw [two_nsmul, Affine.Point.add_self_of_Y_eq hy])
    have hd : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 :=
      (Affine.den_duplication_eq_zero_iff h.1).not.mpr hy
    rw [two_nsmul, Affine.Point.add_self_of_Y_ne hy]
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
    rw [Affine.addX_self_of_Y_ne h.1 hy]
    change (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) *
      ((x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) / (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆))
      = _
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hd]

private theorem w696373 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (w573381 : IsNonarchimedean v)
    {a b : K} (h : v b < v a) : v (a + b) = v a := by
  have h1 : v (a + b) ≤ max (v a) (v b) := w573381 a b
  have h2 : v a ≤ max (v (a + b)) (v (-b)) := by
    simpa using w573381 (a + b) (-b)
  rw [map_neg_eq_map] at h2
  apply le_antisymm
  · exact h1.trans (max_le le_rfl h.le)
  · rcases le_max_iff.mp h2 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.mpr h)

private theorem w087961 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (w573381 : IsNonarchimedean v)
    (W : WeierstrassCurve K) (hW : w689465 v W) {x : K} (hx : 1 ≤ v x) :
    v (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) = v x ^ 4 := by
  obtain ⟨-, h4, w911673, w376869, -⟩ := hW
  have hsub : ∀ a b : K, v (a - b) ≤ max (v a) (v b) := fun a b => by
    simpa [sub_eq_add_neg] using w573381 a (-b)
  have h2 : v 2 ≤ 1 := by
    have := w573381 1 1
    simp only [map_one, max_self] at this
    simpa [one_add_one_eq_two] using this
  have w501123 : v x ≤ v x ^ 4 := le_self_pow₀ hx (by norm_num)
  have hx2 : v x ^ 2 ≤ v x ^ 4 := pow_le_pow_right₀ hx (by norm_num)
  have hxpos : 0 < v x := lt_of_lt_of_le one_pos hx
  have t1 : v (W.b₄ * x ^ 2) < v x ^ 4 := by
    rw [map_mul, map_pow]
    calc v W.b₄ * v x ^ 2 < 1 * v x ^ 2 :=
          mul_lt_mul_of_pos_right (lt_of_le_of_lt h4 w376869) (pow_pos hxpos 2)
      _ ≤ v x ^ 4 := by rw [one_mul]; exact hx2
  have t2 : v (2 * W.b₆ * x) < v x ^ 4 := by
    rw [map_mul, map_mul]
    calc v 2 * v W.b₆ * v x ≤ 1 * v W.b₆ * v x := by gcongr
      _ < 1 * 1 * v x := by
          have := lt_of_le_of_lt w911673 w376869
          gcongr
      _ ≤ v x ^ 4 := by rw [one_mul, one_mul]; exact w501123
  have w823203 : v W.b₈ < v x ^ 4 := lt_of_lt_of_le w376869 (one_le_pow₀ hx)
  have w220781 : v (-(W.b₄ * x ^ 2) - 2 * W.b₆ * x - W.b₈) < v (x ^ 4) := by
    rw [map_pow]
    refine lt_of_le_of_lt (hsub _ _) (max_lt ?_ w823203)
    refine lt_of_le_of_lt (hsub _ _) (max_lt ?_ t2)
    rwa [map_neg_eq_map]
  rw [show x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ =
      x ^ 4 + (-(W.b₄ * x ^ 2) - 2 * W.b₆ * x - W.b₈) by ring, w696373 v w573381 w220781, map_pow]

private theorem w007908 (p : ℕ) [Fact p.Prime] (φ : ZMod p → ℝ) :
    ∏ k ∈ Finset.Ico 1 p, φ (k : ZMod p) = ∏ c ∈ Finset.univ.erase (0 : ZMod p), φ c := by
  have hp := (Fact.out : p.Prime).pos
  refine Finset.prod_nbij' (fun k => (k : ZMod p)) (fun c => c.val) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    rw [ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  · intro c hc
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hc
    simp only [Finset.mem_Ico]
    exact ⟨Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero c).mpr hc), ZMod.val_lt c⟩
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hk.2]
  · intro c _
    simp
  · intro k _
    rfl

private theorem w779320 (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (φ : ZMod p → ℝ) :
    ∏ c ∈ Finset.univ.erase (0 : ZMod p), φ (2 * c) = ∏ c ∈ Finset.univ.erase (0 : ZMod p), φ c := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  refine Finset.prod_nbij' (fun c => 2 * c) (fun c => 2⁻¹ * c) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hc ⊢
    exact mul_ne_zero h2 hc
  · intro c hc
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hc ⊢
    exact mul_ne_zero (inv_ne_zero h2) hc
  · intro c _
    simp [← mul_assoc, inv_mul_cancel₀ h2]
  · intro c _
    simp [← mul_assoc, mul_inv_cancel₀ h2]
  · intro c _
    rfl

variable {F : Type} [Field F] [NumberField F]

theorem w767368 (w703352 : w293809) (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (w573381 : IsNonarchimedean v) (w492572 : WeierstrassCurve F) (hΔ : w492572.Δ ≠ 0)
    (w925635 : w689465 v (w492572.baseChange (AlgebraicClosure F))) (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (w264725 : ∀ T : w316265 w492572, p • T = 0 → w824528 v _ T = 1) :
    v (p : AlgebraicClosure F) ^ (12 * (p - 1)) ≤
      v (algebraMap F (AlgebraicClosure F) w492572.Δ) ^ ((p - 1) * (p ^ 2 - 1)) := by
  set K := AlgebraicClosure F
  set E := w492572.baseChange K with hE
  obtain ⟨e, ⟨he, -⟩, w728137⟩ := w703352 F w492572 p hΔ hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have w537724 : ∀ b, p • e b = 0 := fun b => by
    rw [← map_nsmul]
    convert map_zero e
    ext i
    simp
  have w713276 : ∀ b, b ≠ 0 → e b ≠ 0 := fun b hb h => hb (he (h.trans (map_zero e).symm))
  have w619423 : ∀ b, b ≠ 0 → 1 ≤ v ((e b).xRep 0) := by
    intro b _
    have h1 := w264725 (e b) (w537724 b)
    unfold w824528 at h1
    have hs : √(v E.b₈) < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow]
      exact w925635.2.2.2.1
    by_contra hlt
    push Not at hlt
    have : max (min (v ((e b).xRep 0)) 1) √(v E.b₈) < 1 :=
      max_lt (min_lt_iff.mpr (Or.inl hlt)) hs
    linarith
  have w239453 : ∀ (k : ℕ) b, k • e b = e ((k : ZMod p) • b) := fun k b => by
    rw [← map_nsmul, Nat.cast_smul_eq_nsmul]
  have w788560 : E.Δ = algebraMap F K w492572.Δ := by
    show (w492572.map (algebraMap F K)).Δ = _
    simp
  have w853198 : 0 < v E.Δ := by
    rw [w788560]
    exact v.pos ((map_ne_zero_iff _ (algebraMap F K).injective).mpr hΔ)
  have w502249 : ∀ a, a ≠ 0 → (v E.Δ ^ (p - 1))⁻¹ ≤ v (w546650 E p (e a)) := by
    intro a ha
    set X : ZMod p → ℝ := fun c => v ((e (c • a)).xRep 0) with w836095
    have hX : ∀ c : ZMod p, c ≠ 0 → 1 ≤ X c := fun c hc => w619423 _ (smul_ne_zero hc ha)
    have w538609 : ∀ c : ZMod p, c ≠ 0 →
        v (w526547 E ((e (c • a)).xRep 0)) * X (2 * c) = X c ^ 4 := by
      intro c hc
      have hP := w713276 _ (smul_ne_zero hc ha)
      have w322482 : 2 • e (c • a) = e ((2 * c) • a) := by
        rw [← map_nsmul, mul_smul, two_nsmul, two_smul]
      have w033212 : 2 • e (c • a) ≠ 0 := w322482 ▸ w713276 _ (smul_ne_zero (mul_ne_zero h2 hc) ha)
      have hd := w735473 E _ hP w033212
      simp only [w836095]
      rw [← w322482, ← map_mul, hd, w087961 v w573381 E w925635 (hX c hc)]
    have htc : 1 ≤ v (∏ k ∈ Finset.Ico 1 p, w526547 E ((k • e a).xRep 0)) := by
      rw [map_prod]
      simp_rw [w239453]
      rw [w007908 p (fun c => v (w526547 E ((e (c • a)).xRep 0)))]
      set S := Finset.univ.erase (0 : ZMod p)
      have hQ : ∏ c ∈ S, X (2 * c) = ∏ c ∈ S, X c := w779320 p hp X
      have hmul : (∏ c ∈ S, v (w526547 E ((e (c • a)).xRep 0))) * ∏ c ∈ S, X c =
          ∏ c ∈ S, X c ^ 4 := by
        rw [← hQ, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun c hc => w538609 c (Finset.ne_of_mem_erase hc)
      have w146387 : 1 ≤ ∏ c ∈ S, X c := by
        calc (1 : ℝ) = ∏ c ∈ S, (1 : ℝ) := by simp
          _ ≤ ∏ c ∈ S, X c := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
              fun c hc => hX c (Finset.ne_of_mem_erase hc)
      have w943554 : ∏ c ∈ S, X c ≤ ∏ c ∈ S, X c ^ 4 :=
        Finset.prod_le_prod₀ (fun c _ => v.nonneg _)
          fun c hc => le_self_pow₀ (hX c (Finset.ne_of_mem_erase hc)) (by norm_num)
      by_contra hlt
      push Not at hlt
      have := mul_lt_mul_of_pos_right hlt (lt_of_lt_of_le one_pos w146387)
      linarith
    unfold w546650
    rw [map_div₀, map_pow, map_pow, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (one_le_pow₀ htc) (pow_nonneg (v.nonneg _) _)
  have h1 := congrArg v w728137
  rw [map_mul, map_pow, map_prod, map_one] at h1
  have hcard : (Finset.univ.erase (0 : Fin 2 → ZMod p)).card = p ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  have w800715 : ((v E.Δ ^ (p - 1))⁻¹) ^ (p ^ 2 - 1) ≤
      ∏ a ∈ Finset.univ.erase 0, v (w546650 E p (e a)) := by
    rw [← hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
      fun a ha => w502249 a (Finset.ne_of_mem_erase ha)
  have hfin := mul_le_mul_of_nonneg_left w800715 (pow_nonneg (v.nonneg (p : K)) (12 * (p - 1)))
  rw [h1, inv_pow, ← pow_mul] at hfin
  rw [← w788560]
  have hM : 0 < v E.Δ ^ ((p - 1) * (p ^ 2 - 1)) := pow_pos w853198 _
  rwa [mul_inv_le_iff₀ hM, one_mul] at hfin

end w179091
end w387988
