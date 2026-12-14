module
public import P.M43139

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {K : Type} [Field K] {val : Valuation K (WithZero (Multiplicative ℤ))}
  {W : WeierstrassCurve K}

private lemma w131089 (hW : w136318 val W) (x : K) :
    w526547 W x = 4 * (x ^ 3 + W.a₄ * x + W.a₆) := by
  simp only [w526547, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, hW.a₁_eq,
    hW.a₂_eq, hW.a₃_eq]
  ring

private lemma w910332 (hW : w136318 val W) : val (4 : K) = 1 := by
  have h : (4 : K) = 2 * 2 := by norm_num
  rw [h, map_mul, hW.w215520, one_mul]

private lemma w601171 (hW : w136318 val W) {x : K} (hx : val x ≤ 1) :
    val (w526547 W x) ≤ 1 := by
  rw [w131089 hW, map_mul, w910332 hW, one_mul]
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_))
    hW.w334122)
  · rw [map_pow]
    exact pow_le_one' hx 3
  · rw [map_mul]
    exact mul_le_one' hW.w835782 hx

private lemma w972921 (hW : w136318 val W) {x : K} (hx : 1 < val x) :
    val (w526547 W x) = val x ^ 3 := by
  rw [w131089 hW, map_mul, w910332 hW, one_mul, add_assoc]
  have w800715 : val (W.a₄ * x + W.a₆) < val (x ^ 3) := by
    have h1 : val (W.a₄ * x + W.a₆) ≤ val x := by
      refine (Valuation.map_add _ _ _).trans (max_le ?_ (hW.w334122.trans hx.le))
      rw [map_mul]
      exact mul_le_of_le_one_left' hW.w835782
    refine h1.trans_lt ?_
    rw [map_pow]
    calc val x = val x ^ 1 := (pow_one _).symm
      _ < val x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  rw [Valuation.map_add_eq_of_lt_left _ w800715, map_pow]

open Classical in
private lemma w533768 (hW : w136318 val W) (p : ℕ) (T : W.toAffine.Point) :
    val (w546650 W p T) = (∏ k ∈ Finset.Ico 1 p, val (w526547 W ((k • T).xRep 0))) ^ 2 := by
  rw [w546650, map_div₀, map_pow, map_pow, hW.w339360, one_pow, div_one, map_prod]

open Classical in
theorem w718857 (hW : w136318 val W) {p : ℕ} {T : W.toAffine.Point}
    (h : ∀ k ∈ Finset.Ico 1 p, val ((k • T).xRep 0) ≤ 1) :
    val (w546650 W p T) ≤ 1 := by
  rw [w533768 hW]
  exact pow_le_one' (Finset.prod_le_one fun k hk => w601171 hW (h k hk)) 2

open Classical in
theorem w523735 (hW : w136318 val W) {p : ℕ} {T : W.toAffine.Point}
    (h : ∀ k ∈ Finset.Ico 1 p, 1 < val ((k • T).xRep 0)) :
    val (w546650 W p T) = ∏ k ∈ Finset.Ico 1 p, val ((k • T).xRep 0) ^ 6 := by
  rw [w533768 hW, Finset.prod_congr rfl fun k hk => w972921 hW (h k hk),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← pow_mul]

end w387988
