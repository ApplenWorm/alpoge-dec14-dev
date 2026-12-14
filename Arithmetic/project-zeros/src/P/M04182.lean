module
public import P.M81282
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace w920300.Filter.w166840

def w942977 {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) (z : Fin m → ℤ) : ℝ :=
  Real.exp (-(∑ k, (M *ᵥ fun l => (z l : ℝ)) k ^ 2) / (2 * s ^ 2))

theorem w688593 (d c s b : ℝ) (hd : d ≠ 0) (hs : 0 < s) :
    Real.exp (-(d * b + c) ^ 2 / (2 * s ^ 2)) =
      Real.exp (-(b - -c / d) ^ 2 / (2 * (s / |d|) ^ 2)) := by
  congr 1
  rw [div_pow, sq_abs]
  field_simp
  ring

theorem w781704 (d c s : ℝ) (hd : d ≠ 0) (hs : 0 < s) :
    Summable (fun b : ℤ => Real.exp (-(d * b + c) ^ 2 / (2 * s ^ 2))) ∧
      |∑' b : ℤ, Real.exp (-(d * b + c) ^ 2 / (2 * s ^ 2)) - s / |d| * Real.sqrt (2 * Real.pi)|
        ≤ 1 := by
  simp only [w688593 d c s _ hd hs]
  exact w219174 (s / |d|) (-c / d) (div_pos hs (abs_pos.mpr hd))

def w213769 (m : ℕ) : (Fin m → ℤ) × ℤ ≃ (Fin (m + 1) → ℤ) where
  toFun p := Fin.snoc p.1 p.2
  invFun z := (Fin.init z, z (Fin.last m))
  left_inv p := by simp
  right_inv z := by simp

theorem w990347 {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hM : ∀ k l : Fin (m + 1), k < l → M k l = 0) (s : ℝ) (a : Fin m → ℤ) (b : ℤ) :
    w942977 M s (w213769 m (a, b)) =
      w942977 (fun i j => M i.castSucc j.castSucc) s a *
        Real.exp (-(M (Fin.last m) (Fin.last m) * b +
          ∑ j : Fin m, M (Fin.last m) j.castSucc * a j) ^ 2 / (2 * s ^ 2)) := by
  have w908846 : ∀ i : Fin m,
      (M *ᵥ fun l => ((w213769 m (a, b) l : ℤ) : ℝ)) i.castSucc =
        ((fun i j => M i.castSucc j.castSucc : Matrix (Fin m) (Fin m) ℝ) *ᵥ fun l => (a l : ℝ)) i := by
    intro i
    simp [w213769, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
      hM _ _ (Fin.castSucc_lt_last i)]
  have hlast : (M *ᵥ fun l => ((w213769 m (a, b) l : ℤ) : ℝ)) (Fin.last m) =
      M (Fin.last m) (Fin.last m) * b + ∑ j : Fin m, M (Fin.last m) j.castSucc * a j := by
    simp [w213769, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    ring
  unfold w942977
  rw [← Real.exp_add, Fin.sum_univ_castSucc, hlast]
  simp only [w908846]
  ring_nf

theorem w348802 {s : ℝ} (hs : 0 < s) {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l : Fin m, k < l → M k l = 0) (hd : ∀ l, M l l ≠ 0) :
    Summable (w942977 M s) ∧
      ∑' z, w942977 M s z ≤ ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) + 1) ∧
      ((∀ l, 1 ≤ s / |M l l| * Real.sqrt (2 * Real.pi)) →
        ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) - 1) ≤ ∑' z, w942977 M s z) := by
  induction m with
  | zero =>
    have hg : ∀ z, w942977 M s z = 1 := fun z => by simp [w942977]
    refine ⟨Summable.of_finite, ?_, fun _ => ?_⟩ <;> simp [hg, tsum_fintype]
  | succ m ih =>
    let M' : Matrix (Fin m) (Fin m) ℝ := fun i j => M i.castSucc j.castSucc
    obtain ⟨hsum', w821551, w130709⟩ := ih M'
      (fun k l h => hM _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)) (fun l => hd _)
    let d := M (Fin.last m) (Fin.last m)
    let c : (Fin m → ℤ) → ℝ := fun a => ∑ j : Fin m, M (Fin.last m) j.castSucc * a j
    let K := s / |d| * Real.sqrt (2 * Real.pi)
    let h : (Fin m → ℤ) → ℤ → ℝ := fun a b => Real.exp (-(d * b + c a) ^ 2 / (2 * s ^ 2))
    have w706694 : ∀ a, Summable (h a) ∧ |∑' b, h a b - K| ≤ 1 :=
      fun a => w781704 d (c a) s (hd _) hs
    have hK0 : 0 ≤ K := mul_nonneg (div_nonneg hs.le (abs_nonneg _)) (Real.sqrt_nonneg _)
    have w014067 : ∀ a, ∑' b, h a b ≤ K + 1 := fun a => by
      have := (abs_le.mp (w706694 a).2).2; linarith
    have w137797 : ∀ a, K - 1 ≤ ∑' b, h a b := fun a => by
      have := (abs_le.mp (w706694 a).2).1; linarith
    have hg0 : ∀ a, 0 ≤ w942977 M' s a := fun a => (Real.exp_pos _).le
    have w767044 : ∀ a b, 0 ≤ h a b := fun a b => (Real.exp_pos _).le
    let F : (Fin m → ℤ) × ℤ → ℝ := fun p => w942977 M' s p.1 * h p.1 p.2
    have hF0 : 0 ≤ F := fun p => mul_nonneg (hg0 _) (w767044 _ _)
    have w423081 : ∀ a, Summable fun b => F (a, b) := fun a => (w706694 a).1.mul_left (w942977 M' s a)
    have w440114 : ∀ a, ∑' b, F (a, b) = w942977 M' s a * ∑' b, h a b := fun a =>
      tsum_mul_left (f := h a) (a := w942977 M' s a)
    have w383438 : Summable F := by
      rw [summable_prod_of_nonneg hF0]
      refine ⟨w423081, Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) (hsum'.mul_right (K + 1))⟩
      · rw [w440114]; exact mul_nonneg (hg0 a) (tsum_nonneg (w767044 a))
      · rw [w440114]; exact mul_le_mul_of_nonneg_left (w014067 a) (hg0 a)
    have hcomp : w942977 M s ∘ w213769 m = F := funext fun p => w990347 M hM s p.1 p.2
    have hsum : Summable (w942977 M s) := by
      rw [← (w213769 m).summable_iff, hcomp]; exact w383438
    have w939748 : ∑' z, w942977 M s z = ∑' a, w942977 M' s a * ∑' b, h a b := by
      rw [← (w213769 m).tsum_eq]
      change ∑' p, (w942977 M s ∘ w213769 m) p = _
      rw [hcomp, w383438.tsum_prod' w423081]
      exact tsum_congr w440114
    have hGH : Summable fun a => w942977 M' s a * ∑' b, h a b := by
      simpa only [w440114] using ((summable_prod_of_nonneg hF0).mp w383438).2
    refine ⟨hsum, ?_, fun h1 => ?_⟩
    · rw [w939748, Fin.prod_univ_castSucc]
      calc ∑' a, w942977 M' s a * ∑' b, h a b ≤ ∑' a, w942977 M' s a * (K + 1) :=
            Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (w014067 a) (hg0 a)) hGH
              (hsum'.mul_right _)
        _ = (∑' a, w942977 M' s a) * (K + 1) := tsum_mul_right
        _ ≤ (∏ l : Fin m, (s / |M' l l| * Real.sqrt (2 * Real.pi) + 1)) * (K + 1) :=
            mul_le_mul_of_nonneg_right w821551 (by linarith)
    · have hK1 : 1 ≤ K := h1 (Fin.last m)
      rw [w939748, Fin.prod_univ_castSucc]
      calc (∏ l : Fin m, (s / |M' l l| * Real.sqrt (2 * Real.pi) - 1)) * (K - 1)
            ≤ (∑' a, w942977 M' s a) * (K - 1) :=
            mul_le_mul_of_nonneg_right (w130709 fun l => h1 l.castSucc) (by linarith)
        _ = ∑' a, w942977 M' s a * (K - 1) := tsum_mul_right.symm
        _ ≤ ∑' a, w942977 M' s a * ∑' b, h a b :=
            Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (w137797 a) (hg0 a))
              (hsum'.mul_right _) hGH

theorem w602545 {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : ∀ k l : Fin m, k < l → M k l = 0)
    (hd : ∀ l, M l l ≠ 0) {s : ℝ} (hs : 0 < s) (t : Finset (Fin m → ℤ)) :
    ∑ z ∈ t, w942977 M s z ≤ ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) + 1) := by
  obtain ⟨hsum, w974735, -⟩ := w348802 hs M hM hd
  exact (hsum.sum_le_tsum t fun z _ => (Real.exp_pos _).le).trans w974735

theorem w478362 {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l : Fin m, k < l → M k l = 0) (hd : ∀ l, M l l ≠ 0) {s : ℝ} (hs : 0 < s)
    (h1 : ∀ l, 1 ≤ s / |M l l| * Real.sqrt (2 * Real.pi)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Finset (Fin m → ℤ),
      ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) - 1) ≤ ∑ z ∈ t, w942977 M s z + δ := by
  obtain ⟨hsum, -, w800715⟩ := w348802 hs M hM hd
  have hlt : ∑' z, w942977 M s z - δ < ∑' z, w942977 M s z := by linarith
  obtain ⟨t, ht⟩ := (hsum.hasSum.eventually (Ioi_mem_nhds hlt)).exists
  have ht' : ∑' z, w942977 M s z - δ < ∑ z ∈ t, w942977 M s z := ht
  exact ⟨t, by have := w800715 h1; linarith⟩

end w920300.Filter.w166840
