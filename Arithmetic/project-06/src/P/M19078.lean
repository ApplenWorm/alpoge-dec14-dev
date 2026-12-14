module
public import P.M93393

@[expose] public section

noncomputable section
namespace w439130.w966260.w451509.w207012
open NumberField IsDedekindDomain w439130.w966260.Core

variable {L : Type} [Field L] [NumberField L]

private theorem w326852 (w : w682678 L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    v121985 w (y * y') = v121985 w y + v121985 w y' := by
  unfold v121985
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hy')]
  ring

private theorem w380887 (w : w682678 L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    v121985 w (y / y') = v121985 w y - v121985 w y' := by
  have h := w326852 w (div_ne_zero hy hy') hy'
  rw [div_mul_cancel₀ y hy'] at h
  omega

private theorem w997219 (w : w682678 L) (y : L) (n : ℕ) : v121985 w (y ^ n) = n * v121985 w y := by
  unfold v121985
  rw [map_pow, WithZero.log_pow]
  ring

private theorem w176807 (w : w682678 L) (y : L) : v121985 w (-y) = v121985 w y := by
  unfold v121985
  rw [Valuation.map_neg]

private theorem w536308 (w : w682678 L) {y : L} (hy : y ≠ 0) :
    (w.valuation L y ≤ 1 ↔ 0 ≤ v121985 w y) ∧ (w.valuation L y = 1 ↔ v121985 w y = 0) := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold v121985
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_le_exp]
    constructor <;> intro h <;> omega
  · constructor
    · intro h1
      simp [h1]
    · intro h0
      rw [← he, show WithZero.log (w.valuation L y) = 0 by omega, WithZero.exp_zero]

private theorem w820033 {w : w682678 L} {q : ℕ} (hw : Over w q) : 0 < v121985 w (q : L) := by
  have w190203 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    have h : w.valuation L (algebraMap (𝓞 L) L (q : 𝓞 L)) < 1 := (w.valuation_lt_one_iff_mem _).2 hw.2
    simpa using h
  have h := w536308 w w190203
  have h1 := h.1.1 hlt.le
  have h2 : v121985 w (q : L) ≠ 0 := fun h0 => hlt.ne (h.2.2 h0)
  omega

private theorem w785858 {w : w682678 L} {q : ℕ} (hw : Over w q) {m : ℕ} (hm : ¬ q ∣ m) :
    v121985 w (m : L) = 0 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero q)
  have hmem : (m : 𝓞 L) ∉ w.asIdeal := by
    intro hmem
    obtain ⟨a, b, hab⟩ :=
      (Nat.isCoprime_iff_coprime.2 (hw.1.coprime_iff_not_dvd.2 hm)).map (Int.castRingHom (𝓞 L))
    simp only [eq_intCast, Int.cast_natCast] at hab
    apply w.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← hab]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ a hw.2) (Ideal.mul_mem_left _ b hmem)
  have h1 : w.valuation L (m : L) = 1 := by
    have hle : w.valuation L (algebraMap (𝓞 L) L (m : 𝓞 L)) ≤ 1 := w.valuation_le_one _
    have hnlt : ¬ w.valuation L (algebraMap (𝓞 L) L (m : 𝓞 L)) < 1 :=
      fun h => hmem ((w.valuation_lt_one_iff_mem _).1 h)
    simp only [map_natCast] at hle hnlt
    exact le_antisymm hle (not_lt.1 hnlt)
  exact (w536308 w (Nat.cast_ne_zero.2 hm0)).2.1 h1

private theorem w451696 {w : w682678 L} {q : ℕ} (hw : Over w q) {n : ℕ} (hn : n ≠ 0) :
    v121985 w (n : L) = padicValNat q n * v121985 w (q : L) := by
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n q
  have w392499 : ¬ q ∣ n / q ^ n.factorization q :=
    hw.1.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl hw.1 hn)
  have hm0 : ((n / q ^ n.factorization q : ℕ) : L) ≠ 0 := by
    refine Nat.cast_ne_zero.2 fun h => ?_
    rw [h] at w392499
    exact w392499 (dvd_zero q)
  have w190203 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  conv_lhs => rw [← hsplit]
  rw [Nat.cast_mul, Nat.cast_pow, w326852 w (pow_ne_zero _ w190203) hm0, w997219,
    w785858 hw w392499, Nat.factorization_def n hw.1, add_zero]

private theorem w101309 {w : w682678 L} {q : ℕ} (hw : Over w q) {m : ℤ} (hm : m ≠ 0) :
    v121985 w (m : L) = padicValInt q m * v121985 w (q : L) := by
  have key : v121985 w (m : L) = v121985 w (m.natAbs : L) := by
    rcases Int.natAbs_eq m with h | h
    · conv_lhs => rw [h]
      rw [Int.cast_natCast]
    · conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, w176807]
  rw [key, w451696 hw (Int.natAbs_ne_zero.2 hm)]
  rfl

private theorem w137888 {w : w682678 L} {q : ℕ} (hw : Over w q) {a : ℚ} (ha : a ≠ 0) :
    v121985 w (a : L) = padicValRat q a * v121985 w (q : L) := by
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  rw [Rat.cast_def, w380887 w (Int.cast_ne_zero.2 hnum) (Nat.cast_ne_zero.2 a.den_nz),
    w101309 hw hnum, w451696 hw a.den_nz, padicValRat]
  ring

end w439130.w966260.w451509.w207012

namespace w439130.w966260.w451509
open NumberField IsDedekindDomain w439130.w966260.Core w207012

theorem w854553 : w439130.w966260.w738162.w566276 := by
  intro L _ _ w q hw
  have hq : (0 : ℝ) < v121985 w (q : L) := Int.cast_pos.2 (w820033 hw)
  refine ⟨fun a ha => ?_, fun y y' hy hy' => ?_, fun y hy => ?_⟩
  · unfold w628036
    rw [w137888 hw ha, Int.cast_mul, mul_div_assoc, div_self hq.ne', mul_one]
  · unfold w628036
    rw [w326852 w hy hy', Int.cast_add, add_div]
  · obtain ⟨h1, h2⟩ := w536308 w hy
    unfold w628036
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · rw [le_div_iff₀ hq, zero_mul]
      constructor <;> intro h <;> exact_mod_cast h
    · rw [div_eq_zero_iff, or_iff_left hq.ne']
      constructor <;> intro h <;> exact_mod_cast h

end w439130.w966260.w451509
