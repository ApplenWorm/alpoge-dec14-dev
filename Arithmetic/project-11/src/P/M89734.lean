import Mathlib.NumberTheory.Height.Basic
import P.M56484

section

namespace w403962


def w060813 {ι : Type} [Fintype ι] (t : ι → ℚ) : ℕ :=
  ∏ l, (t l).den

private def w177753 {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) : ℤ :=
  (t l).num * ∏ l' ∈ Finset.univ.erase l, ((t l').den : ℤ)

private def w816834 {ι : Type} (t : ι → ℚ) (l : ι) : ℕ :=
  max (t l).num.natAbs (t l).den

private theorem w004257 {ι : Type} (t : ι → ℚ) (l : ι) : (t l).den ≤ w816834 t l :=
  le_max_right _ _

private theorem w152301 {a : ℤ} {P : ℕ} (hP : 1 ≤ P) (h : a.natAbs ≤ P) :
    w439130.v023688 a ≤ Real.log P := by
  have ha : |(a : ℝ)| ≤ P := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast h
  exact Real.log_le_log (by positivity) (max_le (by exact_mod_cast hP) ha)

private theorem w431873 {ι : Type} [Fintype ι] (t : ι → ℚ) {B : ℝ}
    (hB : ∀ l, Height.logHeight₁ (t l) ≤ B) :
    Real.log (∏ l, w816834 t l : ℕ) ≤ Fintype.card ι * B := by
  have hpos : ∀ l, (w816834 t l : ℝ) ≠ 0 := fun l ↦ by
    have := (t l).den_pos.trans_le (w004257 t l)
    positivity
  push_cast
  rw [Real.log_prod fun l _ ↦ hpos l]
  calc ∑ l, Real.log (w816834 t l) ≤ ∑ _l : ι, B :=
        Finset.sum_le_sum fun l _ ↦ (Rat.logHeight₁_eq_log_max (t l)).ge.trans (hB l)
    _ = Fintype.card ι * B := by simp

private theorem w634846 {ι : Type} [Fintype ι] (t : ι → ℚ) :
    1 ≤ ∏ l, w816834 t l :=
  Finset.one_le_prod fun l _ ↦ (t l).den_pos.trans_le (w004257 t l)

private theorem w448019 {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) :
    (w177753 t l : ℚ) = (w060813 t : ℤ) * t l := by
  rw [w177753, w060813]
  push_cast
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), ← Rat.mul_den_eq_num (t l)]
  ring

private theorem w178801 {q : ℕ} (hq : q.Prime) (r : ℚ) (h : q ∣ r.den) :
    padicValRat q r < 0 := by
  have := Fact.mk hq
  have hnum : ¬ (q : ℤ) ∣ r.num := fun hn ↦ hq.one_lt.ne' <| Nat.dvd_one.mp <|
    r.reduced ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hn) h
  have h1 : 1 ≤ padicValNat q r.den := one_le_padicValNat_of_dvd r.den_nz h
  rw [padicValRat, padicValInt.eq_zero_of_not_dvd hnum]
  omega

theorem w387302 {ι : Type} [Fintype ι] (t : ι → ℚ) {B : ℝ}
    (hB : ∀ l, Height.logHeight₁ (t l) ≤ B) (hB₀ : 0 ≤ B) :
    ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ w439130.v023688 N ≤ Fintype.card ι * B ∧
      (∀ l, w439130.v023688 (x l) ≤ Fintype.card ι * B) ∧
      ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N := by
  classical
  have hsize {a : ℤ} (h : a.natAbs ≤ ∏ l, w816834 t l) : w439130.v023688 a ≤ Fintype.card ι * B :=
    (w152301 (w634846 t) h).trans (w431873 t hB)
  refine ⟨w060813 t, w177753 t, ?_, w448019 t, hsize ?_, fun l ↦ hsize ?_, ?_⟩
  · exact_mod_cast Finset.prod_pos fun l _ ↦ (t l).den_pos
  · rw [Int.natAbs_natCast, w060813]
    exact Finset.prod_le_prod fun l _ ↦ w004257 t l
  · rw [w177753, Int.natAbs_mul, ← Nat.cast_prod, Int.natAbs_natCast,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    exact Nat.mul_le_mul (le_max_left _ _) (Finset.prod_le_prod fun l' _ ↦ w004257 t l')
  · intro q hq w573381 hdvd
    obtain ⟨l, -, hl⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp (Int.natCast_dvd_natCast.mp hdvd)
    exact (w178801 hq (t l) hl).not_ge (w573381 l)

end w403962
