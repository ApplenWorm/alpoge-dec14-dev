import P.M96740
import P.M72413
import P.M56005
import P.M86375

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w439130.w705092.w823593
open Order v256363 Complex

private theorem w883439 (hH : w917394) {d : ℕ} (R : v352400 d) (x : ℝ × ℝ → v114827 d) (hx : Continuous x)
    (h₁ : Function.Periodic x (2 * Real.pi, 0)) (h₂ : Function.Periodic x (0, 2 * Real.pi))
    (g : MulAut (Order.v895175 d)) (hg : w750543 R.K (fun θ => x (θ, θ)) g) :
    ∃ g₁ g₂, w750543 R.K (fun θ => x (θ, 0)) g₁ ∧ w750543 R.K (fun θ => x (0, θ)) g₂ ∧ g = g₂ * g₁ := by
  have H := hH (v114827 d) (MulAut (Order.v895175 d)) R.K R.cocycle
  obtain ⟨g₁, hg₁⟩ := (H.1 (fun θ => x (θ, 0)) (hx.comp (by fun_prop))).1.exists
  obtain ⟨g₂, hg₂⟩ := (H.1 (fun θ => x (0, θ)) (hx.comp (by fun_prop))).1.exists
  refine ⟨g₁, g₂, hg₁, hg₂, ?_⟩
  have hd := (H.2 x g₁ g₂ hx h₁ h₂ hg₁ hg₂).2
  exact (H.1 (fun θ => x (θ, θ)) (hx.comp (by fun_prop))).1.unique hg hd

private theorem w220657 (hN : w335791) {E : Type} [TopologicalSpace E] {d : ℕ}
    (Z : E → Fin d → ℂ) (w512847 : Continuous Z) (hinj : ∀ t, Function.Injective (Z t)) :
    ∃ x : E → v114827 d, Continuous x ∧ ∀ t, v730958 (x t).1 = ∏ i, (X - C (Z t i)) := by
  obtain ⟨-, -, ⟨v, w573381, w295639⟩, -, -⟩ := hN d 0
  refine ⟨fun t => ⟨v (Z t), ?_⟩, ?_, fun t => w295639 (Z t)⟩
  · show (v730958 (v (Z t))).Separable
    rw [w295639]
    exact separable_prod_X_sub_C_iff.mpr (hinj t)
  · exact ((continuousOn_univ.mp w573381.continuousOn).comp w512847).subtype_mk _

private theorem w008772 (m : ℕ) (a : ℝ) :
    exp (m * ((a + 2 * Real.pi : ℝ) : ℂ) * I) = exp (m * (a : ℂ) * I) := by
  have : (m : ℂ) * ((a + 2 * Real.pi : ℝ) : ℂ) * I = m * (a : ℂ) * I + (m : ℂ) * (2 * Real.pi * I) := by
    push_cast; ring
  rw [this, exp_add, exp_nat_mul_two_pi_mul_I, mul_one]

theorem w255181 : w533062 := by
  intro hH hN hC hB d R y hy hinj w795422
  obtain ⟨ω, hω⟩ := w880862.w481693 y hy hinj w795422
  refine ⟨ω, hω.mono fun r hr => ?_⟩
  obtain ⟨L, H, ρ, hL, w119855, hHL, hY⟩ := hr
  intro m x g w295639 w938110
  obtain ⟨Y, w597482, w502759, w776505, w439650, w107008⟩ := hY m
  have hmi : ∀ a b : v114827 d, v730958 a.1 = v730958 b.1 → a = b :=
    fun a b h => Subtype.ext ((hN d b.1).2.2.2.1 a.1 h)
  have w032678 : ∀ l < L, ∀ x' : ℝ → v114827 d, (∀ θ, v730958 (x' θ).1 = ∏ i, (X - C (Y l θ i))) →
      ∀ g', w750543 R.K x' g' → ∃ (g₁ g₂ : MulAut (Order.v895175 d)) (x₂ : ℝ → v114827 d), Continuous x₂ ∧
        (∀ θ, v730958 (x₂ θ).1 = ∏ i, (X - C (Y (l + 1) θ i))) ∧ w750543 R.K x₂ g₂ ∧ g' = g₂ * g₁ ∧
        ∃ col : Fin d → ℕ, Monotone col ∧ w670651 col m g₁ ∧ ∀ p q i j, R.y (x' 0) p = Y l 0 i →
          R.y (x' 0) q = Y l 0 j → (col p = col q ↔ H (l + 1) i = H (l + 1) j) := by
    intro l hl x' hr' g' hg'
    have w717807 : l ≤ L := hl.le
    set T : ℝ × ℝ → Fin d → ℂ := fun θ =>
      H (l + 1) + exp (m * ((θ.1 - θ.2 : ℝ) : ℂ) * I) • (Y l θ.2 - H (l + 1)) with hT
    have w236722 : Continuous T := by
      have := w776505 l
      fun_prop
    have w536135 : ∀ θ i, ‖T θ i - H (l + 1) i‖ ≤ ρ l i := by
      intro θ i
      have h1 := ((w107008 l w717807 θ.2).2 i).1
      simp only [hT, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_sub_cancel_left, norm_mul]
      rw [show (m : ℂ) * ((θ.1 - θ.2 : ℝ) : ℂ) * I = ((m * (θ.1 - θ.2) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact h1
    have hTi : ∀ θ, Function.Injective (T θ) := by
      intro θ i j hij
      by_contra w713276
      by_cases hh : H (l + 1) i = H (l + 1) j
      · apply w713276
        apply (w107008 l w717807 θ.2).1
        have := hij
        simp only [hT, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hh, add_right_inj] at this
        have he := Complex.exp_ne_zero (m * ((θ.1 - θ.2 : ℝ) : ℂ) * I)
        have := mul_left_cancel₀ he this
        linear_combination this
      · have hs := ((w107008 l w717807 θ.2).2 i).2 j hh
        have hi := w536135 θ i
        have hj := w536135 θ j
        have w344810 := (Complex.abs_re_le_norm (T θ i - H (l + 1) i))
        have rj := (Complex.abs_re_le_norm (T θ j - H (l + 1) j))
        rw [Complex.sub_re] at w344810 rj
        rw [hij] at w344810 hi
        rcases hs with hs | hs <;> · rw [abs_le] at w344810 rj; linarith
    obtain ⟨w124289, w254762, w287887⟩ := w220657 hN T w236722 hTi
    have hdiag : x' = fun θ => w124289 (θ, θ) := by
      funext θ
      apply hmi
      rw [hr', w287887]
      simp [hT]
    have hper : ∀ a b : ℝ, w124289 (a + 2 * Real.pi, b) = w124289 (a, b) ∧ w124289 (a, b + 2 * Real.pi) = w124289 (a, b) := by
      intro a b
      constructor <;> apply hmi <;> rw [w287887, w287887]
      · have : T (a + 2 * Real.pi, b) = T (a, b) := by
          simp only [hT]
          rw [show a + 2 * Real.pi - b = (a - b) + 2 * Real.pi by ring, w008772]
        rw [this]
      · have : T (a, b + 2 * Real.pi) = T (a, b) := by
          simp only [hT]
          rw [w439650 l b, ← w008772 m (a - (b + 2 * Real.pi)),
            show a - (b + 2 * Real.pi) + 2 * Real.pi = a - b by ring]
        rw [this]
    obtain ⟨g₁, g₂, hg₁, hg₂, rfl⟩ := w883439 hH R w124289 w254762
      (fun ⟨a, b⟩ => by simpa [Prod.mk_add_mk] using (hper a b).1)
      (fun ⟨a, b⟩ => by simpa [Prod.mk_add_mk] using (hper a b).2) g' (hdiag ▸ hg')
    refine ⟨g₁, g₂, fun θ => w124289 (0, θ), w254762.comp (by fun_prop), fun θ => ?_, hg₂, rfl, ?_⟩
    · rw [w287887, w502759]
      congr 1; funext i; congr 2
      simp only [hT]
      congr 3
      push_cast; ring
    · have hsep : ∀ i j, H (l + 1) i ≠ H (l + 1) j →
          (H (l + 1) i).re + ‖Y l 0 i - H (l + 1) i‖ < (H (l + 1) j).re - ‖Y l 0 j - H (l + 1) j‖ ∨
          (H (l + 1) j).re + ‖Y l 0 j - H (l + 1) j‖ < (H (l + 1) i).re - ‖Y l 0 i - H (l + 1) i‖ := by
        intro i j hij
        have hs := ((w107008 l w717807 0).2 i).2 j hij
        have hi := ((w107008 l w717807 0).2 i).1
        have hj := ((w107008 l w717807 0).2 j).1
        rcases hs with hs | hs
        · left; linarith
        · right; linarith
      have w836948 : ∀ θ : ℝ, v730958 (w124289 (θ, 0)).1 =
          ∏ i, (X - C (H (l + 1) i + exp (m * θ * I) * (Y l 0 i - H (l + 1) i))) := by
        intro θ
        rw [w287887]
        congr 1; funext i; congr 2
        simp [hT]
      obtain ⟨col, hcol, w895881, hrel⟩ := w885176.w505760 hB R (fun θ => w124289 (θ, 0)) (Y l 0) (H (l + 1)) m g₁
        (w254762.comp (by fun_prop)) (w107008 l w717807 0).1 hsep w836948 hg₁
      refine ⟨col, hcol, w895881, fun p q i j hp hq => ?_⟩
      have w783849 : x' 0 = w124289 (0, 0) := by rw [hdiag]
      rw [w783849] at hp hq
      exact hrel p q i j hp hq
  have w534839 : ∀ k, k ≤ L → ∀ x' : ℝ → v114827 d, Continuous x' →
      (∀ θ, v730958 (x' θ).1 = ∏ i, (X - C (Y (L - k) θ i))) → ∀ g', w750543 R.K x' g' →
      ∃ w566256 : List (MulAut (Order.v895175 d)), (∀ ψ ∈ w566256, ∃ col', Monotone col' ∧ w670651 col' m ψ) ∧
        g' = w566256.prod := by
    intro k
    induction k with
    | zero =>
      intro _ x' hx' hr' g' hg'
      refine ⟨[], by simp, ?_⟩
      simp only [List.prod_nil]
      exact w008125.w652757 hC R x' (Y L) (H (L + 1)) (ρ L) g' hx' (by simpa using hr')
        (fun θ i => ((w107008 L le_rfl θ).2 i).1)
        (fun i j hij => ((w107008 L le_rfl 0).2 i).2 j (hHL.ne hij)) hg'
    | succ k ih =>
      intro hk x' _ hr' g' hg'
      obtain ⟨g₁, g₂, x₂, hx₂, hr₂, hg₂, rfl, col, hcol, w895881, -⟩ := w032678 (L - (k + 1)) (by omega) x' hr' g' hg'
      obtain ⟨w566256, w672796, rfl⟩ := ih (by omega) x₂ hx₂
        (by rw [show L - k = L - (k + 1) + 1 by omega]; exact hr₂) g₂ hg₂
      refine ⟨w566256 ++ [g₁], fun ψ hψ => ?_, by simp [List.prod_append]⟩
      rcases List.mem_append.1 hψ with h | h
      · exact w672796 ψ h
      · rw [List.mem_singleton.1 h]; exact ⟨col, hcol, w895881⟩
  have hr0 : ∀ θ, v730958 (x θ).1 = ∏ i, (X - C (Y 0 θ i)) := fun θ => by rw [w597482]; exact w295639 θ
  obtain ⟨g₁, g₂, x₂, hx₂, hr₂, hg₂, rfl, col, hcol, w895881, hrel⟩ := w032678 0 hL x hr0 g w938110
  obtain ⟨w566256, w672796, rfl⟩ := w534839 (L - 1) (by omega) x₂ hx₂
    (by rw [show L - (L - 1) = 0 + 1 by omega]; exact hr₂) g₂ hg₂
  refine ⟨col, g₁, w566256, rfl, hcol, w895881, w672796, fun p q i j hp hq => ?_⟩
  have hz : Y 0 0 = y (circleMap 0 r ω) := by rw [w597482]; simp
  rw [← hz] at hp hq
  rw [hrel p q i j hp hq, w119855]

end w439130.w705092.w823593
