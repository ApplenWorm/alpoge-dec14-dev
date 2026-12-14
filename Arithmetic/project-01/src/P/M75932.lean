import P.M74246
import P.M66878
import P.M78307

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400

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

private theorem w501671 {A : v746865} {d : v622112 A} {n : ℕ} {K : v479324 d n} (hK : K.w306008) {c c' : ℕ}
    (hcc : c + c' ≤ K.Q ^ 9) : 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have w626819 : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.w578368
  have hμ := hK.w837146
  have hq := hK.w654653 60
  have w004267 := hK.w189020 (i := 9) (j := 20) (by norm_num)
  have w822322 := (hK.w654653 9).le
  have e1 : K.S.η * K.μ ≤ K.μ / (K.Q : ℝ) ^ 60 := by
    rw [div_eq_mul_one_div, mul_comm K.μ]
    exact mul_le_mul_of_nonneg_right hK.tr.2 hμ
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 (hK.w456622.2.2.trans e1)
  have w694113 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    calc 2 * (((c : ℝ) + c') * K.D₀) = (2 * ((c : ℝ) + c')) * K.D₀ := by ring
      _ ≤ (K.Q : ℝ) ^ 20 * K.D₀ := mul_le_mul_of_nonneg_right (by linarith) hD.le
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right w694113 hq.le).trans e2

theorem w892042 : w608807 := by
  intro w763812 A d n ι _ _ K dep τ a hK _ T T' U U' ϱ w457498 c c' hT
  obtain ⟨-, -, -, -, -, -, -, mono, both, -, -, -, w081420, -⟩ := w763812.w454235
  obtain ⟨-, -, hI, -, -, -, -, hR, -⟩ := w763812.steps
  obtain ⟨w909964, w277076, w377402⟩ := hT
  have hD := hK.w578368
  have hμ := hK.w837146
  refine ⟨fun w041845 hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    refine ⟨w909964, w277076.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      mono K.S _ _ _ _ w377402 (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans w041845⟩⟩
  obtain ⟨w373508, w839933, w096893⟩ := hT'
  obtain ⟨-, hi, hsup, hinf⟩ := hI A d T T' w909964 w373508
  have hsum : ∀ s : Finset Nat.Primes, ∑ P ∈ s, A.w640768 P T T' * Real.log (P : ℕ) ≤ ((c : ℝ) + c') * K.D₀ := by
    intro s
    have le := (w357961.w927660.w249673 d w909964 w373508).sum_le_tsum s
      fun P _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    unfold w175802.w332695 at hi
    calc ∑ P ∈ s, A.w640768 P T T' * Real.log (P : ℕ) = ∑ P ∈ s, Real.log (P : ℕ) * A.w640768 P T T' :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ 4 - d.deg T - d.deg T' := le.trans hi
      _ ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have w542968 := w081420 K.S (fun P => A.w640768 P T T') (((c : ℝ) + c') * K.D₀) (1 / (K.Q : ℝ) ^ 60)
    (fun _ => ENNReal.toReal_nonneg) (by have := hK.w654653 60; positivity) hsum
  have w001837 := both K.S _ _ _ _ (both K.S _ _ _ _ w377402 w096893) w542968
  have w725415 := w501671 hK hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast; linarith
  refine ⟨⟨v746865.w842092 w909964 w373508, ?_, mono K.S _ _ _ _ w001837 count fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩,
    ⟨v746865.w067405 w909964 w373508, ?_, mono K.S _ _ _ _ w001837 count fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩⟩
  · push_cast; linarith
  · have r := (hR A d P T T' w909964 w373508).1
    have s := w665369 (A.red P T) (A.red P T') (U P E) (U' P E)
    linarith [w919496.w654087 (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T') (U P E ⊔ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
  · push_cast; linarith
  · have r := (hR A d P T T' w909964 w373508).2
    have s := w570256 (A.red P T) (A.red P T') (U P E) (U' P E)
    linarith [w919496.w654087 (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T') (U P E ⊓ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]

end w439130.E.w816080
