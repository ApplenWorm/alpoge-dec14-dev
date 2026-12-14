module
public import P.M59772
public import P.M36246
public import P.M35967

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex w439130.w056416

private theorem w774586 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (τ : Matrix (Fin n) (Fin n) ℂ) :
    ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)).map Complex.im = w197299 U (τ.map Complex.im) := by
  ext i j
  simp [w197299, Matrix.mul_apply, Complex.im_sum, Complex.mul_im, Finset.sum_mul]

private theorem w209014 {n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det)
    (Y : Matrix (Fin n) (Fin n) ℝ) : (w197299 U Y).det = Y.det := by
  have h : (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := ((Int.castRingHom ℝ).map_det U).symm
  rw [w197299, det_mul, det_mul, det_transpose, h]
  rcases Int.isUnit_iff.mp hU with h1 | h1 <;> simp [h1]

private theorem w591210 {n : ℕ} (τ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : ℤ) :
    (τ + Matrix.single 0 0 (k : ℂ)).map Complex.im = τ.map Complex.im := by
  ext i j
  simp only [map_apply, Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> simp

private theorem w302491 {g M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {w175595 : ℝ} (w277847 : 0 < w175595)
    (w513829 : ∀ Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ, w652666 Y →
      (∀ x : Fin (g + 1) → ℝ, w175595 * ∑ j, Y j j * x j ^ 2 ≤ x ⬝ᵥ Y *ᵥ x) ∧
        (∀ i j, i ≤ j → w175595 * Y i i ≤ Y j j) ∧ ∀ i j, w175595 * |Y i j| ≤ Y i i) :
    w669896 (g + 1) M (w175595 / 2) := by
  intro τ hτ
  have hbdd := w564514.w437184 (M := M) hτ
  have w713276 : (Set.range fun Γ : w564514 (g + 1) M => ((Γ.act τ).map Complex.im).det).Nonempty :=
    ⟨_, w564514.v419109 (g + 1) M, rfl⟩
  have hpos : 0 < (((w564514.v419109 (g + 1) M).act τ).map Complex.im).det := hτ.2.det_pos
  have hs := lt_of_lt_of_le hpos (le_csSup hbdd ⟨_, rfl⟩)
  obtain ⟨_, ⟨Γ₀, rfl⟩, h₀⟩ := exists_lt_of_lt_csSup w713276 (half_lt_self hs)
  have w242663 : w137641 (Γ₀.act τ) := Γ₀.w474190 hτ
  obtain ⟨U, hU, w171588⟩ := w384510 w242663.2
  obtain ⟨Γ₁', w407714⟩ := w092695 hM h4 hU
  have hτ₁ : w137641 ((Γ₁'.comp Γ₀).act τ) := (Γ₁'.comp Γ₀).w474190 hτ
  have w019538 : ((Γ₁'.comp Γ₀).act τ).map Complex.im = w197299 U ((Γ₀.act τ).map Complex.im) := by
    rw [w564514.w368680, w407714 _ w242663, w774586]
  obtain ⟨w792484, w417705⟩ := w831402 (g := g) hM h4
    (-round (((Γ₁'.comp Γ₀).act τ) 0 0).re)
  have w598363 : ((w792484.comp (Γ₁'.comp Γ₀)).act τ) = (Γ₁'.comp Γ₀).act τ +
      Matrix.single 0 0 ((-round (((Γ₁'.comp Γ₀).act τ) 0 0).re : ℤ) : ℂ) := by
    rw [w564514.w368680, w417705 _ hτ₁]
  have hτ₂ : w137641 ((w792484.comp (Γ₁'.comp Γ₀)).act τ) := (w792484.comp (Γ₁'.comp Γ₀)).w474190 hτ
  have w049951 : ((w792484.comp (Γ₁'.comp Γ₀)).act τ).map Complex.im = w197299 U ((Γ₀.act τ).map Complex.im) := by
    rw [w598363, w591210, w019538]
  have w271065 : sSup (Set.range fun Γ : w564514 (g + 1) M => ((Γ.act τ).map Complex.im).det) / 2 <
      (((w792484.comp (Γ₁'.comp Γ₀)).act τ).map Complex.im).det := by
    rw [w049951, w209014 hU]
    exact h₀
  have w795422 : |(((w792484.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re| ≤ 1 / 2 := by
    have h : (((w792484.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re =
        (((Γ₁'.comp Γ₀).act τ) 0 0).re - round (((Γ₁'.comp Γ₀).act τ) 0 0).re := by
      rw [w598363]
      simp [sub_eq_add_neg]
    rw [h]
    exact abs_sub_round _
  have hJY := w513829 _ (w049951 ▸ w171588)
  by_cases w117673 : 1 / 2 ≤ (((w792484.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im
  · refine ⟨(w792484.comp (Γ₁'.comp Γ₀)).tow398124, hτ₂, fun x => ?_, fun j => ?_, fun i j => ?_⟩
    · have h2 : 0 ≤ ∑ j, (((w792484.comp (Γ₁'.comp Γ₀)).act τ) j j).im * x j ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg hτ₂.2.diag_pos.le (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_right (half_le_self w277847.le) h2).trans (hJY.1 x)
    · have h := hJY.2.1 0 j (Fin.zero_le j)
      simp only [map_apply] at h
      nlinarith
    · have h := hJY.2.2 i j
      simp only [map_apply] at h
      nlinarith [abs_nonneg (((w792484.comp (Γ₁'.comp Γ₀)).act τ) i j).im]
  · exfalso
    push Not at w117673
    obtain ⟨w753440, w767453⟩ := w280658 (g := g) hM h4
    have h3 := (w767453 _ hτ₂).2
    have hle : ((w753440.act ((w792484.comp (Γ₁'.comp Γ₀)).act τ)).map Complex.im).det ≤
        sSup (Set.range fun Γ : w564514 (g + 1) M => ((Γ.act τ).map Complex.im).det) :=
      le_csSup hbdd ⟨w753440.comp (w792484.comp (Γ₁'.comp Γ₀)), rfl⟩
    have w588651 : 0 < (((w792484.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im := hτ₂.2.diag_pos
    have hn : ‖((w792484.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 =
        (((w792484.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re ^ 2 + (((w792484.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have w584730 := abs_le.mp w795422
    have hlt : ‖((w792484.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 < 1 / 2 := by nlinarith
    have hnpos : 0 < ‖((w792484.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 := by nlinarith
    have hD : 0 < ((w753440.act ((w792484.comp (Γ₁'.comp Γ₀)).act τ)).map Complex.im).det := by
      by_contra hD
      push Not at hD
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hD hnpos.le]
    nlinarith [mul_lt_mul_of_pos_left hlt hD]

theorem w434642 (g : ℕ) {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) : w669896 g M (1 / w600253 g) := by
  cases g with
  | zero =>
    intro τ hτ
    refine ⟨w398124.v419109 0 M, hτ, fun x => ?_, fun j => j.elim0, fun i => i.elim0⟩
    simp
  | succ g =>
    have hD : (w600253 (g + 1) : ℝ) = 2 * w158298 (g + 1) := by
      have h : w600253 (g + 1) = 2 * w158298 (g + 1) := by
        simp only [w600253, w158298]
        ring
      exact_mod_cast h
    have hc : (1 : ℝ) / w600253 (g + 1) = 1 / w158298 (g + 1) / 2 := by
      rw [hD, div_div, mul_comm]
    rw [hc]
    exact w302491 hM h4 (one_div_pos.mpr (Nat.cast_pos.mpr (w343104 _)))
      fun _ w513829 => w513829.w975528

theorem w912291 : w005582 := fun g =>
  ⟨1 / w600253 g, one_div_pos.mpr (Nat.cast_pos.mpr (by unfold w600253; positivity)),
    fun _ hM h4 => w434642 g hM h4⟩

end w439130.w611278
