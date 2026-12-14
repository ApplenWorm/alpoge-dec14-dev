module
public import P.M41975
import P.M11481
import P.M67268
import P.M17797
import P.M36267
import P.M52114
import P.M68071

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

open w063112 w075803.w110713 in
theorem w339918 {K : Type} [Field K] (W : w058570 K) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    w225675 (w851296 W (w886509 (w000129 Y N'))) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N')) ∧
      (∀ v : ℤ, w225675 (w851296 W (w932078 Y N' v)) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N'))) ∧
      w225675 (w457746 W (w000129 Y N')) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N')) := by
  haveI : NeZero Y := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  set V : w131897 → ZMod Y × ZMod N' × ZMod N' := fun o => (v724479 Y 0 o, v724479 N' 1 o, v724479 N' 2 o) with hV
  have w532732 : Loc V := by
    have h0 := (v724198.w333730 (q := Y) (by omega) 0).1
    have h1 := (v724198.w333730 (q := N') (by omega) 1).1
    have h2 := (v724198.w333730 (q := N') (by omega) 2).1
    exact h0.v908891 (h1.v908891 h2)
  have w722820 : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
  have hN1 : (1 : ℝ) ≤ N' := by exact_mod_cast (by omega : 1 ≤ N')
  have w760078 : H V ≤ 2 * Real.log ((Y : ℝ) * N') := by
    have h := w093035 w532732
    have hc : (Fintype.card (ZMod Y × ZMod N' × ZMod N') : ℝ) = (Y : ℝ) * N' * N' := by
      simp [ZMod.card, mul_assoc]
    rw [hc] at h
    have e1 : Real.log ((Y : ℝ) * N' * N') = Real.log Y + Real.log N' + Real.log N' := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    have e2 : Real.log ((Y : ℝ) * N') = Real.log Y + Real.log N' :=
      Real.log_mul (by positivity) (by positivity)
    rw [e1] at h
    rw [e2]
    nlinarith [Real.log_nonneg w722820, Real.log_nonneg hN1]
  have w806241 : w704569 (w886509 (w000129 Y N')) V := by
    intro o o' h
    simp only [hV, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    funext ⟨m, hm⟩
    simp only [w000129, Finset.mem_insert, Finset.mem_singleton] at hm
    show o m = o' m
    rcases hm with rfl | rfl | rfl
    · rw [v724198.w201723 (by omega), v724198.w201723 (by omega)] at h0
      exact (v724198.w185648 _ _).injective h0
    · rw [v724198.w201723 (by omega), v724198.w201723 (by omega)] at h1
      exact (v724198.w185648 _ _).injective h1
    · rw [v724198.w201723 (by omega), v724198.w201723 (by omega)] at h2
      exact (v724198.w185648 _ _).injective h2
  have hL : ∀ v : ℤ, w704569 (w932078 Y N' v) V := by
    intro v o o' h
    simp only [hV, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    simp only [w932078, w258373, w752671, w136914, h0, h1, h2]
  have hT : H (w886509 (w000129 Y N')) ≤ 2 * Real.log ((Y : ℝ) * N') := (w899499 w532732 w806241).trans w760078
  refine ⟨?_, fun v => ?_, ?_⟩
  · have e := w761826 (W := W) (w977788 (w000129 Y N'))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact hT))
  · have e := w761826 (W := W) (w532732.w966344 (hL v))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact (w899499 w532732 (hL v)).trans w760078))
  · have e := (w222774 (W := W) (w000129 Y N')).2
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact hT))

end w883580
