module
public import P.M37865
public import P.M26377
public import P.M14013
public import P.M90746
public import P.M44331
public import P.M77223
public import P.M52070
public import P.M29024
public import P.M01722
public import P.M43613

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}

private theorem w540474 {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (t : ℝ≥0) : w849085 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) t.2
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) t.2
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

omit [W.IsDense] in
private theorem w066758 {a b : ℕ → ℝ → ℝ≥0} (h : ∀ m, ∀ μ ∈ v383305 p, a m μ = b m μ) (E : w131897 → ZMod (p ^ n)) :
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
private theorem w473640 {a b c e : ℕ → ℝ → ℝ≥0} (hab : ∀ m, ∀ μ ∈ v383305 p, a m μ = b m μ)
    (hce : ∀ m, ∀ μ ∈ v383305 p, c m μ = e m μ) (v : OnePoint (ZMod p)) :
    w372404 S n a c E₁ E₂ v = w372404 S n b e E₁ E₂ v := by
  have h1 : w255659 S n a = w255659 S n b := funext (w066758 S hab)
  have h2 : w255659 S n c = w255659 S n e := funext (w066758 S hce)
  simp only [w372404, h1, h2]

private theorem w332791 {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c) (hE : w369767 (v908891 E₁ E₂))
    (t : ℝ≥0) (v : OnePoint (ZMod p)) : w372404 S n (t • a) (t • c) E₁ E₂ v = t • w372404 S n a c E₁ E₂ v := by
  have hl := (w418397 (p := p) hE v).1
  simp only [w372404, w501155]
  rw [w524991 S ha t hl.v206528, w524991 S hc t hl.snd, w903466.w658576]

theorem w094371 (hW : w356041) {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (hac : ∀ i, ∀ μ ∈ v383305 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ v383305 p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : w369767 (v908891 E₁ E₂)) {Δ : Type} {Z : w131897 → Δ} (w512847 : Indep (v908891 E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, v050344 Z (y v)) (s : OnePoint (ZMod p)) :
    v812354 p N (fun v => w372404 S n a c E₁ E₂ v ⊞₂ y v) s =
      (N.card : ℝ≥0) • w372404 S n (a - w518974 N.card a c) (c + w518974 N.card a c) E₁ E₂ s ⊞₂ v812354 p N y s := by
  have hw := w775639 S hW (a := fun _ => a) (c := fun _ => c) (fun _ => ha) (fun _ => hc) (fun _ => hac)
    hk hE w512847 hy s
  obtain ⟨h0, hAC⟩ := w943350 (N := N) hW ha hc hac hk hd
  rw [h0] at hw
  have h2 := le_antisymm hw (sq_nonneg _)
  rw [pow_eq_zero_iff two_ne_zero, dist_eq_zero] at h2
  rw [h2]
  congr 1
  set k : ℝ≥0 := (N.card : ℝ≥0) with w082246
  have w532320 : k ≠ 0 := by
    rw [w082246]
    exact_mod_cast (by omega : N.card ≠ 0)
  have hA := w897255 (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have hC := w156049 (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have eA : w418272 N (fun _ => a) (fun _ => c) = k • (k⁻¹ • w418272 N (fun _ => a) (fun _ => c)) := by
    rw [smul_smul, mul_inv_cancel₀ w532320, one_smul]
  have w164545 : w994188 N (fun _ => a) (fun _ => c) = k • (k⁻¹ • w994188 N (fun _ => a) (fun _ => c)) := by
    rw [smul_smul, mul_inv_cancel₀ w532320, one_smul]
  rw [eA, w164545, w332791 S (w540474 hA _) (w540474 hC _) hE]
  congr 1
  refine w473640 S (fun m μ hμ => ?_) (fun m μ hμ => ?_) s
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    rw [(hAC m μ hμ).1, ← mul_assoc, inv_mul_cancel₀ w532320, one_mul]
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    rw [(hAC m μ hμ).2, ← mul_assoc, inv_mul_cancel₀ w532320, one_mul]

omit [W.IsDense] in
private theorem w550899 {a b c e t : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hb : w849085 n b) (hc : w849085 n c)
    (he : w849085 n e)
    (h : ∀ i, ∀ μ ∈ v383305 p, ((b i μ : ℝ) - a i μ) ^ 2 + ((e i μ : ℝ) - c i μ) ^ 2 = 2 * (t i μ : ℝ) ^ 2) :
    v376252 p n b b + v376252 p n e e + (v376252 p n a a + v376252 p n c c) - 2 * (v376252 p n b a + v376252 p n e c) =
      2 * v376252 p n t t := by
  simp only [v376252, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have w879931 := v817523 (w039053 (p := p) hb i).1 (w039053 (p := p) hb i).1
  have w853003 := v817523 (w039053 (p := p) he i).1 (w039053 (p := p) he i).1
  have w570131 := v817523 (w039053 (p := p) ha i).1 (w039053 (p := p) ha i).1
  have w575191 := v817523 (w039053 (p := p) hc i).1 (w039053 (p := p) hc i).1
  have w211639 := v817523 (w039053 (p := p) hb i).1 (w039053 (p := p) ha i).1
  have w132856 := v817523 (w039053 (p := p) he i).1 (w039053 (p := p) hc i).1
  simp only [w025060]
  have w774279 : Integrable (fun μ => (v036057 p (b i) μ : ℝ) * v036057 p (b i) μ + (v036057 p (e i) μ : ℝ) * v036057 p (e i) μ)
      (w099946 p) := w879931.add w853003
  have w932084 : Integrable (fun μ => (v036057 p (a i) μ : ℝ) * v036057 p (a i) μ + (v036057 p (c i) μ : ℝ) * v036057 p (c i) μ)
      (w099946 p) := w570131.add w575191
  have w662666 : Integrable (fun μ => (v036057 p (b i) μ : ℝ) * v036057 p (a i) μ + (v036057 p (e i) μ : ℝ) * v036057 p (c i) μ)
      (w099946 p) := w211639.add w132856
  have w953906 : Integrable (fun μ => ((v036057 p (b i) μ : ℝ) * v036057 p (b i) μ + (v036057 p (e i) μ : ℝ) * v036057 p (e i) μ) +
      ((v036057 p (a i) μ : ℝ) * v036057 p (a i) μ + (v036057 p (c i) μ : ℝ) * v036057 p (c i) μ)) (w099946 p) := w774279.add w932084
  have w475998 : Integrable (fun μ => 2 * ((v036057 p (b i) μ : ℝ) * v036057 p (a i) μ + (v036057 p (e i) μ : ℝ) * v036057 p (c i) μ))
      (w099946 p) := w662666.const_mul 2
  rw [← integral_add w879931 w853003, ← integral_add w570131 w575191, ← integral_add w774279 w932084, ← integral_add w211639 w132856,
    ← integral_const_mul, ← integral_sub w953906 w475998, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ v383305 p
  · simp only [w883580.v036057, Set.indicator_of_mem hμ]
    linear_combination h i μ hμ
  · simp [w883580.v036057, Set.indicator_of_notMem hμ]

theorem w447928 (hW : w356041) {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (hac : ∀ i, ∀ μ ∈ v383305 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ v383305 p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : w369767 (v908891 E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (v812354 p N (fun v => w372404 S n a c E₁ E₂ v) s) ((N.card : ℝ≥0) • w372404 S n a c E₁ E₂ s) ^ 2 ≤
      2 * N.card ^ 2 * v376252 p n (w518974 N.card a c) (w518974 N.card a c) := by
  have w512847 : Indep (v908891 E₁ E₂) (fun _ : w131897 => ()) := v724198.w873154 hE.1
  have hy : ∀ v ∈ N, v050344 (fun _ : w131897 => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ => by
    intro g _
    have h := smul_comm g (0 : ℝ≥0) (0 : W.M.F)
    simpa only [w903466.v720974] using h
  have hs := w094371 S hW ha hc hac hk hd hE w512847 hy s
  simp only [w903466.w360789, w714229.w971349] at hs
  rw [hs, w903466.v039638, mul_pow]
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
  have hB₁ : w849085 n b₁ := w540474 hA _
  have hB₂ : w849085 n b₂ := w540474 hC _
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
  have h21 : ∀ i, ∀ μ ∈ v383305 p, b₂ i μ ≤ b₁ i μ := fun i μ hμ => by
    rw [← NNReal.coe_le_coe, e₁' i μ hμ, e₂' i μ hμ]
    linarith [w328243 i μ hμ]
  have hca : ∀ i, ∀ μ ∈ v383305 p, c i μ ≤ a i μ := fun i μ hμ => (hac i μ hμ).1
  have hX : w372404 S n (a - t) (c + t) E₁ E₂ s = w372404 S n b₁ b₂ E₁ E₂ s :=
    w473640 S (fun i μ hμ => (e₁ i μ hμ).symm) (fun i μ hμ => (e₂ i μ hμ).symm) s
  rw [hX, v758105, ← w206583, ← w206583, w877101 S hB₁ hB₁ hB₂ hB₂ h21 h21 hE,
    w877101 S ha ha hc hc hca hca hE, w877101 S hB₁ ha hB₂ hc h21 hca hE]
  have key := w550899 (t := t) ha hB₁ hc hB₂ fun i μ hμ => by
    rw [e₁' i μ hμ, e₂' i μ hμ]
    ring
  rw [key]
  have w053627 : ((k : ℝ)) ^ 2 = (N.card : ℝ) ^ 2 := by simp [w082246]
  rw [w053627]
  ring_nf
  exact le_rfl

end w883580.Cone
