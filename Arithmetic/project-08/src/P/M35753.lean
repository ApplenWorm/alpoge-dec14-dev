module
public import P.M88671

@[expose] public section

noncomputable section

namespace w387988.w623502

open w387988.w897473

variable {k E : Type} [Field k] [Field E] [Algebra k E]

private lemma w874680 (s : PowerSeries k) :
    Valued.v ((s : LaurentSeries k) - HahnSeries.C (PowerSeries.constantCoeff s)) < 1 := by
  have h : Valued.v ((s - PowerSeries.C (PowerSeries.constantCoeff s) : PowerSeries k) :
      LaurentSeries k) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := by
    rw [LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero]
    intro n hn
    obtain rfl : n = 0 := by omega
    simp
  rw [PowerSeries.coe_sub, PowerSeries.coe_C] at h
  exact h.trans_lt (by simp)

private def w607693 (ψ : E →ₐ[k] LaurentSeries k) :
    Valuation E (WithZero (Multiplicative ℤ)) :=
  Valued.v.comap (ψ : E →+* LaurentSeries k)

private lemma w198809 (ψ : E →ₐ[k] LaurentSeries k) (x : E) :
    w607693 ψ x = Valued.v (ψ x) :=
  rfl

private lemma w603876 (ψ : E →ₐ[k] LaurentSeries k) (c : k) :
    w607693 ψ (algebraMap k E c) ≤ 1 := by
  rw [w198809, ψ.commutes, LaurentSeries.algebraMap_apply, ← PowerSeries.coe_C]
  exact (LaurentSeries.val_le_one_iff_eq_coe k _).2 ⟨_, rfl⟩

private lemma w923911 (ψ : E →ₐ[k] LaurentSeries k) {x : E}
    {s : PowerSeries k} (hs : ψ x = s) :
    w607693 ψ (x - algebraMap k E (PowerSeries.constantCoeff s)) < 1 := by
  rw [w198809, map_sub, ψ.commutes, hs, LaurentSeries.algebraMap_apply]
  exact w874680 s

private lemma w805276 (ψ : E →ₐ[k] LaurentSeries k) {x : E}
    (hx : IsIntegral k x) : w607693 ψ x ≤ 1 := by
  set w := w607693 ψ
  let f : k →+* w.integer :=
    (algebraMap k E).codRestrict w.integer (w603876 ψ)
  obtain ⟨p, hp, hpx⟩ := hx
  refine (Valuation.integer.integers w).isIntegral_iff_v_le_one.1 ⟨p.map f, hp.map f, ?_⟩
  rwa [Polynomial.eval₂_map]

private lemma w588386 (ψ : E →ₐ[k] LaurentSeries k) {x : E}
    (hx : IsAlgebraic k x) : ∃ c : k, algebraMap k E c = x := by
  obtain ⟨s, hs⟩ := (LaurentSeries.val_le_one_iff_eq_coe k (ψ x)).1
    (w805276 ψ hx.isIntegral)
  set z := x - algebraMap k E (PowerSeries.constantCoeff s)
  have hz : w607693 ψ z < 1 := w923911 ψ hs.symm
  refine ⟨PowerSeries.constantCoeff s, ?_⟩
  by_contra w713276
  have w333658 : z ≠ 0 := sub_ne_zero.2 (Ne.symm w713276)
  have hinv : w607693 ψ z⁻¹ ≤ 1 :=
    w805276 ψ
      (hx.sub (isAlgebraic_algebraMap (PowerSeries.constantCoeff s))).inv.isIntegral
  exact (((w607693 ψ).val_lt_one_iff w333658).1 hz).not_ge hinv

theorem w825683 : w108508 := by
  intro k E _ _ _ ψ
  have hO := Valuation.isEquiv_valuation_valuationSubring (w607693 ψ)
  refine ⟨fun x hx => w588386 ψ hx,
    (w607693 ψ).valuationSubring,
    ⟨w603876 ψ, fun y hy => ?_⟩,
    fun x s hs => hO.lt_one_iff_lt_one.1 (w923911 ψ hs)⟩
  obtain ⟨s, hs⟩ := (LaurentSeries.val_le_one_iff_eq_coe k (ψ y)).1 hy
  exact ⟨_, hO.lt_one_iff_lt_one.1 (w923911 ψ hs.symm)⟩

end w387988.w623502
