import Mathlib
import P.M33870
import P.M96595
import P.M51919
import P.M21923

namespace v648205

namespace w507089

namespace w836705

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma w223264 (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (if 0 < x * y then (1 : ℤˣ) else -1) =
      (if 0 < x then (1 : ℤˣ) else -1) * (if 0 < y then (1 : ℤˣ) else -1) := by
  rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy
  · rw [if_pos (mul_pos_of_neg_of_neg hx hy), if_neg (not_lt.mpr hx.le), if_neg (not_lt.mpr hy.le)]
    decide
  · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos hx hy).le), if_neg (not_lt.mpr hx.le),
      if_pos hy]
    decide
  · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg hx hy).le), if_pos hx,
      if_neg (not_lt.mpr hy.le)]
    decide
  · rw [if_pos (mul_pos hx hy), if_pos hx, if_pos hy]
    decide

private noncomputable def v393615 (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] : Kˣ →* (↥(w685162 K M) → ℤˣ) where
  toFun a v := if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1
  map_one' := by
    funext v
    simp
  map_mul' a b := by
    funext v
    simp only [Units.val_mul, map_mul, Pi.mul_apply]
    exact w223264 _ _ (by simp) (by simp)

omit [IsGalois K M] in
private lemma v832753 (a : Kˣ) (v : ↥(w685162 K M)) :
    v393615 K M a v = if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1 := rfl

private lemma w210224 : (v393615 K M).ker = w646210 K M := by
  ext a
  rw [MonoidHom.mem_ker, w825554, funext_iff]
  constructor
  · intro h v w573381
    have := h ⟨v, w573381⟩
    rw [v832753, Pi.one_apply] at this
    by_contra hc
    rw [if_neg hc] at this
    exact absurd this (by decide : (-1 : ℤˣ) ≠ 1)
  · intro h v
    rw [v832753, Pi.one_apply, if_pos (h v.1 v.2)]

private lemma w864533 : Function.Surjective (v393615 K M) := by
  classical
  intro f
  let s : {v : InfinitePlace K // v.IsReal} → Kˣ := fun v =>
    if h : v ∈ w685162 K M then (if f ⟨v, h⟩ = 1 then 1 else -1) else 1
  obtain ⟨b, -, hb⟩ := w435568 (K := K) ∅ (by simp) (fun _ => 0) (fun _ => 1) s
  refine ⟨b, ?_⟩
  funext v
  rw [v832753]
  have w401429 : s v.1 = if f v = 1 then 1 else -1 := by
    simp only [s, dif_pos v.2]
  have hb' := hb v.1
  rw [w401429] at hb'
  rcases Int.units_eq_one_or (f v) with h1 | h1
  · rw [if_pos h1] at hb'
    rw [h1, if_pos (hb'.mpr (by simp))]
  · have w713276 : f v ≠ 1 := by rw [h1]; decide
    rw [if_neg w713276] at hb'
    rw [h1, if_neg]
    rw [hb']
    simp

theorem w995754 : (w646210 K M).index = 2 ^ (w685162 K M).card := by
  rw [← w210224, Subgroup.index_ker,
    (MonoidHom.range_eq_top (f := v393615 K M)).mpr w864533, Subgroup.card_top,
    Nat.card_fun, Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int,
    Nat.card_eq_fintype_card, Fintype.card_coe]

end w836705

end w507089

end v648205
