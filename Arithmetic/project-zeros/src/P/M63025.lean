module
public import P.M28524
public import P.M41928
public import P.M50049
public import P.M39815
public import Mathlib.LinearAlgebra.Matrix.Transvection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w644876
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662 w920300.w047857

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : w672285 W (m + 1)} {Z : Fin (r + 1) → w131897 → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

private theorem w918549 {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (s : R) (w : Matrix ι ι R) :
    transvection a b s * w = w.updateRow a (w a + s • w b) := by
  ext k l
  by_cases hk : k = a
  · subst hk
    simp [Matrix.updateRow_self, Matrix.transvection_mul_apply_same]
  · rw [Matrix.updateRow_ne hk]
    exact Matrix.transvection_mul_apply_of_ne (i := a) (j := b) k l hk s w

private theorem w606286 {n : ℕ} {d : Fin (r + 1) → ℕ → ℝ≥0} (hd : w228431 n d) (i : Fin (r + 1)) (j : ℕ) :
    w357961.w075803.w499190 (fun k : Fin n => v133105 n d (i, k)) j = d i j := by
  rw [← w346855 hd i j, Finset.sum_filter]
  rfl

private theorem w943518 (hξ : w092834 S U lam m ξ) {d : Fin (r + 1) → ℕ → ℝ≥0}
    (hd : w228431 (m + 1) d) (hrd : ∀ (i : Fin r) (j : ℕ), d i.castSucc j ≤ d i.succ j)
    (w512847 : w369767 fun ω α => Z α ω) (x : v608917 p) :
    ξ Z 1 (v133105 (m + 1) d) = ξ Z (w846005 r x) (v133105 (m + 1) d) := by
  have hQ := w745841 r
    (fun M : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p) =>
      IsUnit M.det → ξ Z (M * w846005 r x) (v133105 (m + 1) d) = ξ Z (w846005 r x) (v133105 (m + 1) d))
    (fun _ => by rw [Matrix.one_mul])
    (fun M i s ih w557112 => by
      have w713276 : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
      have w944241 : IsUnit M.det := by
        rwa [Matrix.det_mul, Matrix.det_transvection_of_ne _ _ w713276, one_mul] at w557112
      have hfr : w012146 (M * w846005 r x) :=
        w920300.w296662.w565755.v249888.w413537.w008069
          (by rw [Matrix.det_mul, w507908, mul_one]; exact w944241)
      have hs := hξ.2.w381272 Z (M * w846005 r x) (v133105 (m + 1) d) i.castSucc i.succ 0 s w713276 w512847 hfr
        (fun j => by rw [Nat.add_zero, w606286 hd, w606286 hd]; exact hrd i j)
      rw [pow_zero, one_mul] at hs
      rw [Matrix.mul_assoc, w918549]
      exact hs.trans (ih w944241)) (-x)
  have h := hQ (by rw [w507908]; exact isUnit_one)
  rw [w700195, neg_add_cancel, w582252] at h
  exact h

private theorem w109571 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam)
    (hξ : w092834 S U lam m ξ) (hc : w228431 (m + 1) c) {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : w228431 (m + 1) y) (hyf : ∀ (i : Fin r) (j : ℕ), y i.succ j ≤ y i.castSucc j)
    (w512847 : w369767 fun ω α => Z α ω) (x : v608917 p) :
    w530770 (w541456 S (m + 1) (w908345 y U) (fun ω α => Z α ω)) (ξ Z (w846005 r x) (v133105 (m + 1) c)) =
      w362081 p (m + 1) (w908345 y U) (w908345 c U) := by
  classical
  have hyr : w228431 (m + 1) (y ∘ Fin.rev) := ⟨fun i => hy.1 _, fun i j hj => hy.2 _ j hj⟩
  have w227885 : ∀ (i : Fin r) (j : ℕ), (y ∘ Fin.rev) i.castSucc j ≤ (y ∘ Fin.rev) i.succ j := by
    intro i j
    simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
    exact hyf (Fin.rev i) j
  have w167635 : w541456 S (m + 1) (w908345 y U) (fun ω α => Z α ω) = ξ Z (w846005 r x) (v133105 (m + 1) (y ∘ Fin.rev)) := by
    change w883580.Cone.v896483 S (m + 1) (w908345 (y ∘ Fin.rev) U) (fun ω α => Z α ω) = _
    rw [w382380 S hyr hU hUI w512847, ← hξ.2.base Z _ w512847]
    exact w943518 S hξ hyr w227885 w512847 x
  rw [w167635, w121437 S hU hUI ok hξ hyr hc w512847 x]
  unfold w362081 w183652
  have h := Equiv.sum_comp Fin.revPerm fun i => w883580.Cone.v376252 p (m + 1) (w908345 y U i) (w908345 c U (Fin.rev i))
  simp only [Fin.revPerm_apply, Fin.rev_rev] at h
  exact h

theorem w999815 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam)
    (hξ : w092834 S U lam m ξ) (hc : w228431 (m + 1) c) (hfc : w518834 p (w908345 c U)) {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : w228431 (m + 1) y) (hfy : w518834 p (w908345 y U)) (w512847 : w369767 fun ω α => Z α ω) (x : v608917 p) :
    w530770 (w541456 S (m + 1) (w908345 y U) (fun ω α => Z α ω)) (ξ Z (w846005 r x) (v133105 (m + 1) c)) =
      w362081 p (m + 1) (w908345 y U) (w908345 c U) := by
  by_cases hg : ∃ μ ∈ v383305 p, w357961.w560388.w868153 U μ ≠ 0
  · obtain ⟨μ, hμ, w304165⟩ := hg
    refine w109571 S hU hUI ok hξ hc hy (fun i j => ?_) w512847 x
    have h := hfy i j μ hμ
    simp only [w908345, Pi.smul_apply, smul_eq_mul] at h
    exact le_of_mul_le_mul_right h (pos_iff_ne_zero.2 w304165)
  · push_neg at hg
    have w152636 : w357961.w560388.w868153 U = 0 := by
      funext μ
      by_cases hμU : μ ∈ U
      · exact hg μ (hUI hμU)
      · simp [w357961.w560388.w868153, Set.indicator_of_notMem hμU]
    have hy0 : w908345 y U = w908345 (0 : Fin (r + 1) → ℕ → ℝ≥0) U := by
      funext i j
      simp [w908345, w152636]
    rw [hy0]
    exact w109571 S hU hUI ok hξ hc ⟨fun _ _ _ _ => le_rfl, fun _ _ _ => rfl⟩
      (fun _ _ => le_rfl) w512847 x

end w920300.w047857.w644876
