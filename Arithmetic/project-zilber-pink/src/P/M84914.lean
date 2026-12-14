import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959

private theorem w665369 {L : Type*} [Lattice L] [w919496 L] (a a' b b' : L) :
    w919496.v560712 (a ⊔ a') (b ⊔ b') ≤ w919496.v560712 a b + w919496.v560712 a' b' := by
  have right := w919496.w886451 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [w919496.w654087 (a ⊔ a') (b ⊔ a') (b ⊔ b'), w919496.w886451 a b a']

private theorem w570256 {L : Type*} [Lattice L] [w919496 L] (a a' b b' : L) :
    w919496.v560712 (a ⊓ a') (b ⊓ b') ≤ w919496.v560712 a b + w919496.v560712 a' b' := by
  have right := w919496.w899867 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [w919496.w654087 (a ⊓ a') (b ⊓ a') (b ⊓ b'), w919496.w899867 a b a']

private theorem w501671 {A : v166225} {n : ℕ} {K : v479324 A n} (hK : K.w306008) {c c' : ℕ} {X : ℝ}
    (hX : X ≤ ((c : ℝ) + c') * K.D₀) (hcc : c + c' ≤ K.Q ^ 9) :
    2 * X / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have w626819 : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.w578368
  have hq := hK.w654653 60
  have w004267 := hK.w189020 (i := 9) (j := 20) (by norm_num)
  have w822322 := (hK.w654653 9).le
  have e1 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.μ / (K.Q : ℝ) ^ 60 :=
    calc (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ := hK.w096252
      _ ≤ 1 / (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hK.tr.2 hK.w837146
      _ = K.μ / (K.Q : ℝ) ^ 60 := by ring
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 e1
  have w694113 : 2 * X ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    have w033666 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    linarith
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right w694113 hq.le).trans e2

theorem w892042 : w608807 := by
  intro w411657 A n ι _ _ K dep τ a hK _ T T' U U' ϱ w457498 c c' hT
  have w072617 := w411657 K.S
  obtain ⟨w909964, w277076, w377402⟩ := hT
  have hD := hK.w578368
  have hμ := hK.w837146
  refine ⟨fun w041845 hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    exact ⟨w909964, w277076.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      w072617.mono w377402 (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP E hE => (hP E hE).trans w041845⟩
  obtain ⟨w373508, w839933, w096893⟩ := hT'
  obtain ⟨hsum, hsup, hinf, bsup, w212762⟩ := K.S.w727006.box.sup T T' w909964 w373508
  have hε : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 60 := by
    have := hK.w654653 60
    positivity
  have hX : 4 - A.v957260 T - A.v957260 T' ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have w725415 := w501671 hK hX hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (4 - A.v957260 T - A.v957260 T') / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast
    linarith
  have w770819 := w072617.and (w072617.and w377402 w096893) (w072617.w298296 bsup hsum hε)
  have w554569 := w072617.and (w072617.and w377402 w096893) (w072617.w298296 w212762 hsum hε)
  refine ⟨⟨v166225.w842092 w909964 w373508, ?_, w072617.mono w770819 count fun P _ hP E hE => ?_⟩,
    ⟨v166225.w067405 w909964 w373508, ?_, w072617.mono w554569 count fun P _ hP E hE => ?_⟩⟩
  · push_cast
    linarith
  · linarith [w665369 (A.v040221 P T) (A.v040221 P T') (U P E) (U' P E),
      w919496.w654087 (A.v040221 P (T ⊔ T')) (A.v040221 P T ⊔ A.v040221 P T') (U P E ⊔ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]
  · push_cast
    linarith
  · linarith [w570256 (A.v040221 P T) (A.v040221 P T') (U P E) (U' P E),
      w919496.w654087 (A.v040221 P (T ⊓ T')) (A.v040221 P T ⊓ A.v040221 P T') (U P E ⊓ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]

end w439130.w906888.w682013.v992012
