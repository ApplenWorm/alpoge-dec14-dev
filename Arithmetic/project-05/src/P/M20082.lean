module
public import P.M84184

@[expose] public section

noncomputable section
namespace w439130.w966260.Loc
open NumberField IsDedekindDomain w439130.w966260.Core

variable {L : Type} [Field L] [NumberField L]

theorem w977802 {w : w682678 L} {q c : ℕ} (hw : Over w q) (hc : Nat.Coprime q c) :
    w.valuation L (c : L) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) c, HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  obtain ⟨u, v, h⟩ := Nat.isCoprime_iff_coprime.2 hc
  have h' := congrArg (Int.cast : ℤ → 𝓞 L) h
  push_cast at h'
  have w313712 : (1 : 𝓞 L) ∈ w.asIdeal :=
    h' ▸ add_mem (Ideal.mul_mem_left _ _ hw.2) (Ideal.mul_mem_left _ _ hmem)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 w313712)

theorem w656846 {w : w682678 L} {q m : ℕ} (hw : Over w q) (hm : m ≠ 0) :
    w.valuation L (m : L) = w.valuation L (q : L) ^ padicValNat q m := by
  have e := Nat.ordProj_mul_ordCompl_eq_self m q
  have hc := Nat.coprime_ordCompl hw.1 hm
  rw [Nat.factorization_def m hw.1] at e hc
  conv_lhs => rw [← e]
  rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, w977802 hw hc, mul_one]

theorem w215751 {w : w682678 L} {q : ℕ} (hw : Over w q) {n : ℤ} (hn : n ≠ 0) :
    w.valuation L (n : L) = w.valuation L (q : L) ^ padicValInt q n := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · have hk : k ≠ 0 := by rintro rfl; simp at hn
    simpa [padicValInt] using w656846 hw hk
  · have hk : k ≠ 0 := by rintro rfl; simp at hn
    simpa [padicValInt] using w656846 hw hk

theorem w339799 {w : w682678 L} {q : ℕ} (hw : Over w q) {r : ℚ} (hr : r ≠ 0) :
    w.valuation L (r : L) = w.valuation L (q : L) ^ padicValRat q r := by
  have w190203 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hx0 : w.valuation L (q : L) ≠ 0 := (Valuation.ne_zero_iff _).2 w190203
  rw [Rat.cast_def, map_div₀, w215751 hw (Rat.num_ne_zero.2 hr),
    w656846 hw r.den_nz, padicValRat, zpow_sub₀ hx0, zpow_natCast, zpow_natCast]

end w439130.w966260.Loc

open NumberField IsDedekindDomain w439130.w966260.Core w439130.w966260.Loc in
theorem w439130.w966260.Loc.w095847 : w439130.w966260.Loc.w968437 := by
  unfold w439130.w966260.Loc.w968437 w439130.w966260.Loc.w961495
  intro L _ _ w q N r hw hr
  have w190203 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hx0 : 0 < w.valuation L (q : L) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 w190203)
  have hx1 : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q]
    exact (w.valuation_lt_one_iff_mem (q : 𝓞 L)).2 hw.2
  rw [w339799 hw hr, map_zpow₀, zpow_le_zpow_iff_right_of_lt_one₀ hx0 hx1]
