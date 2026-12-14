module
public import P.M35826
public import P.M59085

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v307400.w038003
open w883580 w883580.Cone w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {E₁ E₂ : w131897 → ZMod (p ^ n)}

omit [W.IsDense] in
theorem w299792 {a b : ℕ → ℝ → ℝ≥0} (h : ∀ m, ∀ μ ∈ v383305 p, a m μ = b m μ) (E : w131897 → ZMod (p ^ n)) :
    w255659 S n a E = w255659 S n b E := by
  unfold w255659
  congr 1
  funext m
  congr 1
  funext μ
  simp only [w883580.v036057, Set.indicator]
  split_ifs with hμ
  · simp [h m μ hμ, h (m + 1) μ hμ]
  · rfl

omit [W.IsDense] in
theorem w054366 {a b c e : ℕ → ℝ → ℝ≥0} (hab : ∀ m, ∀ μ ∈ v383305 p, a m μ = b m μ)
    (hce : ∀ m, ∀ μ ∈ v383305 p, c m μ = e m μ) (v : OnePoint (ZMod p)) :
    w372404 S n a c E₁ E₂ v = w372404 S n b e E₁ E₂ v := by
  have h1 : w255659 S n a = w255659 S n b := funext (w299792 S hab)
  have h2 : w255659 S n c = w255659 S n e := funext (w299792 S hce)
  simp only [w372404, h1, h2]

theorem w762905 {m : Measure ℝ} {A C B₁ B₂ T F : ℝ → ℝ} (κ : ℝ)
    (w732227 : Integrable (fun μ => A μ * A μ) m) (w491196 : Integrable (fun μ => C μ * C μ) m)
    (hB₁ : Integrable (fun μ => B₁ μ * B₁ μ) m) (hB₂ : Integrable (fun μ => B₂ μ * B₂ μ) m)
    (w414016 : Integrable (fun μ => T μ * T μ) m) (hF : Integrable F m)
    (h : ∀ μ, κ ^ 2 * (B₁ μ * B₁ μ + B₂ μ * B₂ μ) =
      κ ^ 2 * (A μ * A μ + C μ * C μ) - 2 * κ * F μ + 2 * κ ^ 2 * (T μ * T μ)) :
    κ ^ 2 * ((∫ μ, B₁ μ * B₁ μ ∂m) + ∫ μ, B₂ μ * B₂ μ ∂m) =
      κ ^ 2 * ((∫ μ, A μ * A μ ∂m) + ∫ μ, C μ * C μ ∂m) - 2 * κ * (∫ μ, F μ ∂m) +
        2 * κ ^ 2 * ∫ μ, T μ * T μ ∂m := by
  have e : ∫ μ, κ ^ 2 * (B₁ μ * B₁ μ + B₂ μ * B₂ μ) ∂m =
      ∫ μ, (κ ^ 2 * (A μ * A μ + C μ * C μ) - 2 * κ * F μ + 2 * κ ^ 2 * (T μ * T μ)) ∂m :=
    integral_congr_ae (Filter.Eventually.of_forall h)
  have w674330 : Integrable (fun μ => κ ^ 2 * (A μ * A μ + C μ * C μ)) m := (w732227.add w491196).const_mul _
  have w399631 : Integrable (fun μ => 2 * κ * F μ) m := hF.const_mul _
  have w756327 : Integrable (fun μ => κ ^ 2 * (A μ * A μ + C μ * C μ) - 2 * κ * F μ) m := w674330.sub w399631
  have w514551 : Integrable (fun μ => 2 * κ ^ 2 * (T μ * T μ)) m := w414016.const_mul _
  rw [integral_add w756327 w514551, integral_sub w674330 w399631] at e
  simp only [integral_const_mul] at e
  rw [integral_add hB₁ hB₂, integral_add w732227 w491196] at e
  linear_combination e

omit [W.IsDense] in
theorem w926511 {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (t : ℝ≥0) : w849085 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) t.2
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) t.2
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

theorem w441396 (hW : w356041) {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (hac : ∀ m, ∀ μ ∈ v383305 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (N : Finset (OnePoint (ZMod p)))
    (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ v383305 p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : w369767 (v908891 E₁ E₂)) (s : OnePoint (ZMod p)) :
    w225675 (v812354 p N (fun v => w372404 S n a c E₁ E₂ v) s) ^ 2 =
      (N.card : ℝ) ^ 2 * w548253 p n a c - 2 * N.card * w579473 p n a c +
        2 * (N.card : ℝ) ^ 2 * v376252 p n (w518974 N.card a c) (w518974 N.card a c) := by
  have w512847 : Indep (v908891 E₁ E₂) (fun _ : w131897 => ()) := v724198.w873154 hE.1
  have hy : ∀ v ∈ N, v050344 (fun _ : w131897 => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ => by
    intro g _
    have h := smul_comm g (0 : ℝ≥0) (0 : W.M.F)
    simpa only [w903466.v720974] using h
  have hs := w094371 S hW ha hc hac hk hd hE w512847 hy s
  simp only [w903466.w360789, w714229.w971349] at hs
  rw [hs, w903466.w889675, mul_pow]
  set k : ℝ≥0 := (N.card : ℝ≥0) with w082246
  set t := w518974 N.card a c with w709570
  have w532320 : k ≠ 0 := by
    rw [w082246]
    exact_mod_cast (by omega : N.card ≠ 0)
  obtain ⟨-, hAC⟩ := w943350 (N := N) hW ha hc hac hk hd
  have hA := w897255 (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have hC := w156049 (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  set b₁ := k⁻¹ • w418272 N (fun _ => a) (fun _ => c) with hb₁
  set b₂ := k⁻¹ • w994188 N (fun _ => a) (fun _ => c) with hb₂
  have hB₁ : w849085 n b₁ := w926511 hA _
  have hB₂ : w849085 n b₂ := w926511 hC _
  have e₁ : ∀ i, ∀ μ ∈ v383305 p, b₁ i μ = a i μ - t i μ := fun i μ hμ => by
    simp only [hb₁, Pi.smul_apply, smul_eq_mul]
    rw [(hAC i μ hμ).1, ← mul_assoc, inv_mul_cancel₀ w532320, one_mul]
  have e₂ : ∀ i, ∀ μ ∈ v383305 p, b₂ i μ = c i μ + t i μ := fun i μ hμ => by
    simp only [hb₂, Pi.smul_apply, smul_eq_mul]
    rw [(hAC i μ hμ).2, ← mul_assoc, inv_mul_cancel₀ w532320, one_mul]
  have hcard : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  have w328243 : ∀ i, ∀ μ ∈ v383305 p, (c i μ : ℝ) + t i μ + t i μ ≤ a i μ := fun i μ hμ => by
    have hμ0 : 0 < μ := lt_trans one_pos (w885806.w771551 hW hμ)
    simp only [w709570, w518974]
    split_ifs with heq
    · simp only [NNReal.coe_zero, add_zero]
      exact_mod_cast (hac i μ hμ).1
    · rcases hd i μ hμ with h | ⟨h1, -⟩
      · exact absurd h heq
      · have ht : ((μ.toNNReal / (N.card : ℝ≥0) : ℝ≥0) : ℝ) = μ / N.card := by
          rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le, NNReal.coe_natCast]
        rw [ht]
        have : 2 * μ / N.card = μ / N.card + μ / N.card := by ring
        linarith
  have e₁' : ∀ i, ∀ μ ∈ v383305 p, (b₁ i μ : ℝ) = a i μ - t i μ := fun i μ hμ => by
    rw [e₁ i μ hμ, NNReal.coe_sub]
    have := w328243 i μ hμ
    have h0 : (0 : ℝ) ≤ c i μ := NNReal.coe_nonneg _
    exact_mod_cast (by linarith : (t i μ : ℝ) ≤ a i μ)
  have e₂' : ∀ i, ∀ μ ∈ v383305 p, (b₂ i μ : ℝ) = c i μ + t i μ := fun i μ hμ => by
    rw [e₂ i μ hμ, NNReal.coe_add]
  have hX : w372404 S n (a - t) (c + t) E₁ E₂ s = w372404 S n b₁ b₂ E₁ E₂ s :=
    w054366 S (fun i μ hμ => (e₁ i μ hμ).symm) (fun i μ hμ => (e₂ i μ hμ).symm) s
  rw [hX, w569116.w461574 S hB₁ hB₂ hE s]
  have w053627 : ((k : ℝ)) ^ 2 = (N.card : ℝ) ^ 2 := by simp [w082246]
  rw [w053627]
  simp only [w548253, w579473, v376252, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hT : ∀ μ, (w883580.v036057 p (b₁ i) μ : ℝ) = w883580.v036057 p (a i) μ - w883580.v036057 p (t i) μ := fun μ => by
    by_cases hμ : μ ∈ v383305 p
    · simp only [w883580.v036057, Set.indicator_of_mem hμ]
      exact e₁' i μ hμ
    · simp [w883580.v036057, Set.indicator_of_notMem hμ]
  have hT₂ : ∀ μ, (w883580.v036057 p (b₂ i) μ : ℝ) = w883580.v036057 p (c i) μ + w883580.v036057 p (t i) μ := fun μ => by
    by_cases hμ : μ ∈ v383305 p
    · simp only [w883580.v036057, Set.indicator_of_mem hμ]
      exact e₂' i μ hμ
    · simp [w883580.v036057, Set.indicator_of_notMem hμ]
  have hF : ∀ μ, (v383305 p).indicator (fun μ => ((a i μ : ℝ) - c i μ) * μ) μ =
      (N.card : ℝ) * w883580.v036057 p (t i) μ * (w883580.v036057 p (a i) μ - w883580.v036057 p (c i) μ) := fun μ => by
    by_cases hμ : μ ∈ v383305 p
    · have hμ0 : 0 < μ := lt_trans one_pos (w885806.w771551 hW hμ)
      simp only [w883580.v036057, Set.indicator_of_mem hμ, w709570, w518974]
      split_ifs with heq
      · simp [heq]
      · rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le, NNReal.coe_natCast]
        have hc0 : (N.card : ℝ) ≠ 0 := hcard.ne'
        rw [show (N.card : ℝ) * (μ / N.card) = μ by field_simp]
        ring
    · simp [w883580.v036057, Set.indicator_of_notMem hμ]
  have pa := (w039053 (p := p) ha i).1
  have pc := (w039053 (p := p) hc i).1
  have pb₁ := (w039053 (p := p) hB₁ i).1
  have pb₂ := (w039053 (p := p) hB₂ i).1
  have w570131 := v817523 pa pa
  have w575191 := v817523 pc pc
  have w875840 := v817523 pb₁ pb₁
  have w766445 := v817523 pb₂ pb₂
  have w773620 := v817523 pa pb₁
  have w901435 := v817523 pa pc
  have w211639 := v817523 pb₁ pa
  have w399756 := v817523 pb₁ pc
  have w795789 : Integrable (fun μ => (w883580.v036057 p (t i) μ : ℝ) * w883580.v036057 p (t i) μ) (w099946 p) := by
    refine ((w570131.sub (w773620.const_mul 2)).add w875840).congr (Filter.Eventually.of_forall fun μ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hT μ]
    ring
  have w768789 : Integrable (fun μ => (v383305 p).indicator (fun μ => ((a i μ : ℝ) - c i μ) * μ) μ) (w099946 p) := by
    refine ((((w570131.sub w901435).sub w211639).add w399756).const_mul (N.card : ℝ)).congr
      (Filter.Eventually.of_forall fun μ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hF μ, hT μ]
    ring
  have w167635 : ∀ μ, (N.card : ℝ) ^ 2 * ((w883580.v036057 p (b₁ i) μ : ℝ) * w883580.v036057 p (b₁ i) μ +
      (w883580.v036057 p (b₂ i) μ : ℝ) * w883580.v036057 p (b₂ i) μ) =
      (N.card : ℝ) ^ 2 * ((w883580.v036057 p (a i) μ : ℝ) * w883580.v036057 p (a i) μ + (w883580.v036057 p (c i) μ : ℝ) * w883580.v036057 p (c i) μ) -
        2 * N.card * (v383305 p).indicator (fun μ => ((a i μ : ℝ) - c i μ) * μ) μ +
        2 * (N.card : ℝ) ^ 2 * ((w883580.v036057 p (t i) μ : ℝ) * w883580.v036057 p (t i) μ) := fun μ => by
    rw [hT μ, hT₂ μ, hF μ]
    ring
  have key := w762905 (m := w099946 p) (N.card : ℝ) w570131 w575191 w875840 w766445 w795789 w768789 w167635
  rw [← integral_indicator w196528]
  simp only [w025060]
  linear_combination key

end w920300.v307400.w038003
