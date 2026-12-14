module
public import P.M74337
public import P.M02251

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {K : Type} [Field K] {val : Valuation K (WithZero (Multiplicative ℤ))}
  {W : WeierstrassCurve K}

private lemma w871370 : w419911 val (0 : W.toAffine.Point) := Or.inl rfl

private lemma w419911.neg' (hW : w136318 val W) {T : W.toAffine.Point}
    (hT : w419911 val T) : w419911 val (-T) := by
  classical
  simpa using w419911.v121055 hW w871370 hT

open Classical in
private lemma w419911.add' (hW : w136318 val W) {S T : W.toAffine.Point}
    (hS : w419911 val S) (hT : w419911 val T) :
    w419911 val (S + T) := by
  simpa using w419911.v121055 hW hS (w419911.neg' hW hT)

open Classical in
private lemma w419911.w183437 (hW : w136318 val W) {T : W.toAffine.Point}
    (hT : w419911 val T) (n : ℕ) : w419911 val (n • T) := by
  induction n with
  | zero => simpa using (w871370 : w419911 val (0 : W.toAffine.Point))
  | succ n ih => simpa [succ_nsmul] using w419911.add' hW ih hT

open Classical in
private lemma w380881 (hW : w136318 val W) {p : ℕ} [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) {d : ZMod p} (hd : d ≠ 0) {a : Fin 2 → ZMod p}
    (h : w419911 val (e (d • a))) : w419911 val (e a) := by
  have hk := w419911.w183437 hW h (d⁻¹).val
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val, smul_smul,
    inv_mul_cancel₀ hd, one_smul] at hk
  exact hk
open Classical in
theorem w483124 (hW : w136318 val W) {p : ℕ} [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) (he : Function.Injective e) (c : ZMod p)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (w009678 : c ≠ -1)
    (w963259 : ∀ a, val ((e a).xRep 0) ≤ 1 → val ((e (c • a)).xRep 0 - (e a).xRep 0) < 1) :
    ∀ a, a ≠ 0 → w419911 val (e a) := by
  intro a ha
  by_contra hk
  have hk' := hk
  simp only [w419911, not_or, not_lt] at hk'
  obtain ⟨w284325, hx1⟩ := hk'
  have w713276 : ∀ b, b ≠ 0 → e b ≠ 0 := fun b hb h => hb (he (h.trans e.map_zero.symm))
  have hca : c • a ≠ 0 := smul_ne_zero hc0 ha
  have hx2 : val ((e (c • a)).xRep 0) ≤ 1 := by
    have h : (e (c • a)).xRep 0 = ((e (c • a)).xRep 0 - (e a).xRep 0) + (e a).xRep 0 := by ring
    rw [h]
    exact (Valuation.map_add _ _ _).trans (max_le (w963259 a hx1).le hx1)
  have w780043 : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  have w730691 : c + 1 ≠ 0 := fun h => w009678 (eq_neg_of_add_eq_zero_left h)
  rcases w745880 hW (w713276 _ hca) w284325 hx2 hx1 (w963259 a hx1) with h | h
  · rw [← map_add, ← one_smul (ZMod p) a, smul_smul, mul_one, ← add_smul] at h
    exact hk (w380881 hW e w730691 h)
  · rw [← map_sub, ← one_smul (ZMod p) a, smul_smul, mul_one, ← sub_smul] at h
    exact hk (w380881 hW e w780043 h)

end w387988
