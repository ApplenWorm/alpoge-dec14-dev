import P.M18426
import P.M62700
import P.M86999

open scoped NNReal BigOperators

noncomputable section

namespace w403962.w982958

open w357961 w357961.w075803 w903466

private lemma w075633 {P : ℕ} (hP : 0 < P) (n : ℕ) {l : ℝ} (h : Real.log P ≤ l) :
    (P : ℝ) ^ n ≤ Real.exp (n * l) := by
  rw [← Real.exp_log (Nat.cast_pos.2 hP), ← Real.exp_nat_mul]
  gcongr

def w617480 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (z : σ → ℝ) (π : ℝ),
    w265253 Z z π → w505523 S Z (π + ∑ α, 2 * Real.exp (n * S.w768481 - z α)) 0

theorem w160872 : w617480 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w208019, w597254, -⟩ := w776761
  intro A d n S σ _ _ Z z π w512847
  refine ⟨∅, by simp, fun P hP _ => ?_⟩
  have hq : ∀ α : σ, 1 ≤ (fun _ => (P : ℕ) ^ n) α := fun _ => Nat.one_le_pow _ _ P.2.pos
  obtain ⟨E, hE⟩ := w597254 _ Z _ w512847.1 (w208019 Z z π w512847 _ hq)
  refine ⟨E, hE.1, hE.2.trans ?_⟩
  gcongr with α
  split_ifs
  · positivity
  · rw [Real.exp_sub, ← mul_div_assoc]
    gcongr
    push_cast
    exact w075633 P.2.pos n (S.w535101 P hP).2

def w244829 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    w505523 S Z p m → α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        w505523 S (w626543 Z α γ β χ) p (m + 2 * T)

theorem w915416 : w244829 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w265442, -⟩ := w776761
  obtain ⟨-, -, -, -, -, -, -, w546358, hAnd, -, -, -, -, w252407, -⟩ := w464206
  intro A d n S σ _ _ Z p m α γ β χ T w512847 hαγ hβ hT
  refine w546358 S _ _ _ _ (hAnd S _ _ _ _ w512847 (w252407 S β T hβ hT)) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, -, hu⟩
  exact ⟨_, w265442 _ Z E p α γ β χ hE hαγ hu⟩

def w941954 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → w226370) (p m m' : ℝ) (M : Matrix τ σ ℤ),
    w505523 S Z p m →
        S.w992336 m'
        (fun P => Function.Surjective (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVec) →
    w505523 S (fun β ω => ∑ α, M β α * Z α ω) p (m + m')

theorem w876524 : w941954 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w725063, -⟩ := w776761
  obtain ⟨-, -, -, -, -, -, -, w546358, hAnd, -⟩ := w464206
  intro A d n S σ _ _ τ _ _ Z p m m' M w512847 hM
  refine w546358 S _ _ _ _ (hAnd S _ _ _ _ w512847 hM) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, hs⟩
  let Φ := (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom
  refine ⟨_, w725063 _ Z E p _ Φ hE hs fun ω => ?_⟩
  funext β
  simp [Φ, Matrix.mulVec, dotProduct]

private lemma w238771 {σ : Type} [Fintype σ] {n : ℕ} {J t : ℝ} {z : σ → ℝ}
    (w513829 : 20 ≤ J) (w463900 : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t) (hz : ∀ α, t ^ 2 ≤ z α)
    (hcard : (Fintype.card σ : ℝ) ≤ J) :
    ∑ α, 2 * Real.exp (n * (11 * t) - z α) ≤ J⁻¹ := by
  have w632629 : 0 < J := by linarith
  have w946225 : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have w220495 (α : σ) : 2 * Real.exp (n * (11 * t) - z α) ≤ 2 * (J ^ 3)⁻¹ := by
    rw [← Real.exp_log (pow_pos w632629 3), ← Real.exp_neg]
    gcongr
    rw [Real.log_pow]
    push_cast
    nlinarith [hz α, mul_nonneg (w946225.trans w463900) (by linarith : (0 : ℝ) ≤ t - 11 * n - 20)]
  calc ∑ α, 2 * Real.exp (n * (11 * t) - z α)
      ≤ Fintype.card σ * (2 * (J ^ 3)⁻¹) := by
        have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun α _ => w220495 α
        rwa [Finset.card_univ, nsmul_eq_mul] at h
    _ ≤ J * (2 * (J ^ 3)⁻¹) := by gcongr
    _ = 2 / J * J⁻¹ := by field_simp
    _ ≤ J⁻¹ := mul_le_of_le_one_left (by positivity) ((div_le_one w632629).2 (by linarith))

def w841477 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → w226370) (z : σ → ℝ) (π : ℝ),
    w222001 S b J t → w799988 n b C S.w888671 J t → w265253 Z z π → (∀ α, t
        ^ 2 ≤ z α) → (Fintype.card σ : ℝ) ≤ J →
    w505523 S Z (π + J⁻¹) 0

theorem w369508 : w841477 := by
  intro A d n S σ _ _ b C J t Z z π hS w886819 w512847 hz hcard
  have hsum := w238771 w886819.w310904 w886819.w115411 w886819.w959163.2.1 hz hcard
  rw [← hS.w768481] at hsum
  obtain ⟨B, hB, hE⟩ := w160872 S Z z π w512847
  refine ⟨B, hB, fun P hP w982678 => ?_⟩
  obtain ⟨E, hE⟩ := hE P hP w982678
  exact ⟨E, hE.1, hE.2.trans (by linarith)⟩

end w403962.w982958
