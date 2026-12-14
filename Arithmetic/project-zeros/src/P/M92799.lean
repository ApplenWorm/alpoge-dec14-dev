module

public import P.M06834
import P.M71103
import P.M07097
import P.M74262

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

namespace w831772

variable {A : v746865} {k : ℕ} (F : w831772 A k)

theorem w654148 {p : ℚ × ℚ} (hp : p ≠ 0) :
    F.w931005 = (1 - 1 / (k : ℝ)) * ∑ v, w530770 (F.w846178 v) ((F.E.v565840.v892529 ((F.node v : ℚ), 1)).v933416 F.E.w492462) -
      (1 - 1 / (2 * k : ℝ)) * w225675 ((F.E.v565840.v892529 p).v933416 F.E.w492462) ^ 2 + 1 / 2 * ∑ v, w225675 (F.w846178 v) ^ 2 := by
  have hk : (k : ℝ) ≠ 0 := by
    have := F.two_le
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    exact this.ne'
  have w181890 : (F.E.w492462 : ℝ) = k * F.w669257 := by
    have h : F.E.w492462 = ∑ v, F.E.R v := rfl
    rw [h]
    simp [F.w282092]
  have w495259 : ∀ v, (F.E.v565840.v892529 ((F.node v : ℚ), 1)).v463997 = ∑ v, (F.E.z v).v463997 :=
    fun v => F.E.w818702 (by simp)
  have hmp : (F.E.v565840.v892529 p).v463997 = ∑ v, (F.E.z v).v463997 := F.E.w818702 hp
  have w254702 : ∀ (x : A.M.F) (c : ℝ),
      w225675 (x.v933416 c) ^ 2 = w225675 x ^ 2 + 2 * c * x.v463997 + c ^ 2 * w357961.v296260 (A.M.Sub Unit) := by
    intro x c
    rw [← w206583, w560912.w129695, w560912.w744319, w560912.w669734, w206583]
    ring
  have w477050 : F.E.v565840.w545985 F.E.v565840 = w225675 (F.E.v565840.v892529 p) ^ 2 := w904492.w569116.w439138 _ hp
  have h1 : ∑ v, w530770 (F.w846178 v) ((F.E.v565840.v892529 ((F.node v : ℚ), 1)).v933416 F.E.w492462) =
      ∑ v, w530770 (F.E.z v) (F.E.v565840.v892529 ((F.node v : ℚ), 1)) + (F.E.w492462 : ℝ) * ∑ v, (F.E.z v).v463997 +
        k * (F.w669257 * (∑ v, (F.E.z v).v463997 + F.E.w492462 * w357961.v296260 (A.M.Sub Unit))) := by
    simp only [w846178, w560912.w129695, w560912.w744319, w560912.w669734, w495259,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have h2 : ∑ v, w225675 (F.w846178 v) ^ 2 = ∑ v, w225675 (F.E.z v) ^ 2 + 2 * F.w669257 * ∑ v, (F.E.z v).v463997 +
      k * ((F.w669257 : ℝ) ^ 2 * w357961.v296260 (A.M.Sub Unit)) := by
    simp only [w846178, w254702, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have h3 := w254702 (F.E.v565840.v892529 p) F.E.w492462
  rw [hmp] at h3
  rw [h1, h2, h3, w931005, w477050, w181890]
  field_simp
  ring

end w831772

end w920300.w403676
