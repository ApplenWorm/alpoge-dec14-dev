import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

namespace w452357

open MeasureTheory Set
open scoped ENNReal NNReal
open w772194 (v506607 w142498)

def v475981 (n : ℕ) : Prop := ∃ C : ℝ≥0, ∀ (X : Type) [TopologicalSpace X] (U : w166840 X n)
  (ι : Type) [Fintype ι] (g : ι → X → ℂ) (c : ℝ), U.w169128 → (∀ i, U.w750543 (g i)) → 0 ≤ c →
    ∀ x₀ ∈ U.Ω, 0 < v728589 g x₀ →
    ∃ F ∈ U.v124024 (U.v434556 g c (n + 1)), F x₀ = 1 ∧ (∀ x ∈ U.v288850 (U.p x₀), x ≠ x₀ → F x = 0) ∧
      U.v296260 (fun x => ‖F x‖ₑ ^ 2 * U.v434556 g c (n + 1) x) ≤
        ENNReal.ofReal ((C : ℝ) * (1 + w142498 (U.p x₀)) ^ n * v728589 g x₀ ^ (-c))

theorem w584610 {m : ℕ} (v : v506607 m) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem w876385 {m : ℕ} (v : v506607 (m + 1)) : w142498 v = ‖v 0‖ ^ 2 + w142498 (Fin.tail v : v506607 m) := by
  unfold w142498
  rw [Fin.sum_univ_succ]
  rfl

theorem v831154 (G : v506607 0 → ℝ≥0∞) : ∫⁻ ξ, G ξ = G 0 := by
  have h : G = fun _ => G 0 := funext fun ξ => congrArg G (Subsingleton.elim ξ 0)
  rw [h, lintegral_const, volume_pi, Measure.pi_univ]
  simp

theorem v665726 : v475981 0 := by
  classical
  refine ⟨1, ?_⟩
  intro X _ U ι _ g c _ _ _ x₀ hx₀ hs
  let F : X → ℂ := fun x => if x = x₀ then 1 else 0
  have hsum : U.v296260 (fun x => ‖F x‖ₑ ^ 2 * U.v434556 g c (0 + 1) x) =
      ENNReal.ofReal (v728589 g x₀ ^ (-c)) := by
    unfold w166840.v296260
    rw [v831154]
    have hmem : x₀ ∈ U.v288850 0 := ⟨hx₀, Subsingleton.elim _ _⟩
    rw [tsum_eq_single (⟨x₀, hmem⟩ : U.v288850 0)]
    · simp only [F, w166840.v434556, ite_true]
      have h0 : w142498 (U.p x₀) = 0 := by simp [w142498]
      rw [h0, ENNReal.ofReal_rpow_of_pos hs]
      simp
    · intro y hy
      have : (y : X) ≠ x₀ := fun h => hy (Subtype.ext h)
      simp [F, this]
  refine ⟨F, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro O σ _
    have h : F ∘ σ = fun _ => (F ∘ σ) 0 := funext fun ξ => congrArg (F ∘ σ) (Subsingleton.elim ξ 0)
    rw [h]
    exact differentiableOn_const _
  · intro x hx
    have : x ≠ x₀ := fun h => hx (h ▸ hx₀)
    simp [F, this]
  · rw [hsum]; exact ENNReal.ofReal_lt_top
  · simp [F]
  · intro x _ w713276
    simp [F, w713276]
  · rw [hsum]
    simp

theorem w852960 {X : Type} {n : ℕ} (U : w166840 X (n + 1)) (x₀ : X)
    (h : MvPolynomial.eval (U.p x₀) U.Δ ≠ 0) :
    (U.slice (Fin.cons (U.p x₀ 0) 0)).Δ ≠ 0 := by
  intro h0
  apply h
  have h1 := congrArg (MvPolynomial.eval (Fin.tail (U.p x₀))) h0
  simp only [w166840.slice, map_zero] at h1
  rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁] at h1
  rw [MvPolynomial.eval]
  convert h1 using 2
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [Fin.tail]

theorem v639272 (w099264 : w962545) (w855606 : v938478) (n : ℕ) (ih : v475981 n) : v475981 (n + 1) := by
  obtain ⟨C₁, hC₁⟩ := ih
  obtain ⟨C₂, hC₂⟩ := w855606 n
  refine ⟨C₂ * C₁, ?_⟩
  intro X _ U ι _ g c hU hg hc x₀ hx₀ hs
  set a : v506607 (n + 1) := Fin.cons (U.p x₀ 0) 0 with ha
  have hΔ : (U.slice a).Δ ≠ 0 := w852960 U x₀ (hU.2.1 x₀ hx₀)
  obtain ⟨hS, -, w903666, -⟩ := (w099264 n X U hU).2 a hΔ
  have w903681 : ∀ x ∈ U.Ω, U.p x 0 = U.p x₀ 0 → x ∈ (U.slice a).Ω := by
    intro x hx hx0
    refine ⟨hx, ?_⟩
    simp [a, hx0]
  have w635304 : x₀ ∈ (U.slice a).Ω := w903681 x₀ hx₀ rfl
  obtain ⟨f, hf, hf1, w029106, hfm⟩ :=
    hC₁ X (U.slice a) ι g c hS (fun i => w903666 _ (hg i)) hc x₀ w635304 hs
  obtain ⟨F, hF, hFf, w115941⟩ := hC₂ X U a ι g c (n + 1) hU hΔ hg hc (by omega) f hf
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · rw [hFf w635304]; exact hf1
  · intro x hx w713276
    have hxp : U.p x = U.p x₀ := hx.2
    have hxS : x ∈ (U.slice a).Ω := w903681 x hx.1 (by rw [hxp])
    rw [hFf hxS]
    refine w029106 x ⟨hxS, ?_⟩ w713276
    show Fin.tail (U.p x) = Fin.tail (U.p x₀)
    rw [hxp]
  · have hna : w142498 a = ‖U.p x₀ 0‖ ^ 2 := by
      rw [w876385]
      have : w142498 (Fin.tail a : v506607 n) = 0 := by simp [w142498, a, Fin.tail]
      rw [this]; simp [a]
    have hnp := w876385 (U.p x₀)
    have hT := w584610 (Fin.tail (U.p x₀) : v506607 n)
    have hA : 0 ≤ ‖U.p x₀ 0‖ ^ 2 := by positivity
    have w890153 : 0 ≤ v728589 g x₀ ^ (-c) := Real.rpow_nonneg hs.le _
    have key : (1 + w142498 a) * (1 + w142498 (Fin.tail (U.p x₀) : v506607 n)) ^ n ≤
        (1 + w142498 (U.p x₀)) ^ (n + 1) := by
      rw [pow_succ', hna, hnp]
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) n)
        (pow_nonneg (by linarith) n) (by linarith)
    calc _ ≤ _ := w115941
      _ ≤ (C₂ : ℝ≥0∞) * ENNReal.ofReal (1 + w142498 a) * ENNReal.ofReal
            ((C₁ : ℝ) * (1 + w142498 ((U.slice a).p x₀)) ^ n * v728589 g x₀ ^ (-c)) := by gcongr
      _ = ENNReal.ofReal ((C₂ : ℝ) * (1 + w142498 a) *
            ((C₁ : ℝ) * (1 + w142498 (Fin.tail (U.p x₀) : v506607 n)) ^ n * v728589 g x₀ ^ (-c))) := by
          rw [← ENNReal.ofReal_coe_nnreal (p := C₂), ← ENNReal.ofReal_mul C₂.coe_nonneg,
            ← ENNReal.ofReal_mul (p := (C₂ : ℝ) * (1 + w142498 a))
              (mul_nonneg C₂.coe_nonneg (by linarith [w584610 a]))]
          rfl
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          push_cast
          have e1 : (C₂ : ℝ) * (1 + w142498 a) *
              ((C₁ : ℝ) * (1 + w142498 (Fin.tail (U.p x₀) : v506607 n)) ^ n * v728589 g x₀ ^ (-c)) =
              ((C₂ : ℝ) * C₁ * v728589 g x₀ ^ (-c)) *
                ((1 + w142498 a) * (1 + w142498 (Fin.tail (U.p x₀) : v506607 n)) ^ n) := by ring
          have e2 : (C₂ : ℝ) * C₁ * (1 + w142498 (U.p x₀)) ^ (n + 1) * v728589 g x₀ ^ (-c) =
              ((C₂ : ℝ) * C₁ * v728589 g x₀ ^ (-c)) * (1 + w142498 (U.p x₀)) ^ (n + 1) := by ring
          rw [e1, e2]
          exact mul_le_mul_of_nonneg_left key
            (mul_nonneg (mul_nonneg C₂.coe_nonneg C₁.coe_nonneg) w890153)

theorem all (w099264 : w962545) (w855606 : v938478) : ∀ n, v475981 n
  | 0 => v665726
  | n + 1 => v639272 w099264 w855606 n (all w099264 w855606 n)

end w452357

theorem w452357 : w054242 := by
  intro _ w099264 w855606 n
  obtain ⟨C, hC⟩ := w452357.all w099264 w855606 n
  exact ⟨C, hC⟩

end w439130.w705092.v651840
