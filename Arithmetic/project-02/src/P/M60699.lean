import P.M98742
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical

namespace w403728

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem w056629 (k : w032377) [w030724 Ω F] (hB : v696127 L t) (hg : 2 ≤ w236986 Ω F) {X : Frame Ω F}
    {b : w267866 L t} {S : w753444 L} {M : w289150 Ω F S} (hM : w887255 X b.1 M) {m : ℕ} (hm : 1 ≤ m) {q : F}
    (hq : q ∈ X.R m 0) (h1 : ∀ i, M.w393737 X m i q ≤ 1) (β : S.w931005) : q * M.gen X β ^ m ∈ M.v129527 β := by
  obtain ⟨-, w472461, hgen, -, -⟩ := k.form.w382262 L Ω F t hB hg X b S M hM
  have w107972 : ∀ i, M.v i (M.gen X β / X.D (M.z i) ^ (-1 : ℤ)) = 1 → M.v i (q * M.gen X β ^ m) ≤ 1 := by
    intro i hi
    have hD : X.D (M.z i) ≠ 0 := by
      intro h0
      rw [h0] at hi
      simp at hi
    have e : q * M.gen X β ^ m = q / X.D (M.z i) ^ (m : ℤ) * (M.gen X β / X.D (M.z i) ^ (-1 : ℤ)) ^ m := by
      rw [zpow_neg_one, zpow_natCast]
      field_simp
      ring
    rw [e, map_mul, map_pow, hi, one_pow, mul_one]
    exact h1 i
  refine ⟨fun x hx => ?_, w107972 _ (hgen β).1, w107972 _ (hgen β).2.1⟩
  have w255491 : x.v494659 (-(m * X.K x)) q := by
    have := (k.w482450.w335429 Ω F _ q).1 hq x
    simpa [Frame.R] using this
  have hgx : x.v494659 (m * X.K x) (M.gen X β ^ m) := by
    by_cases h0 : M.gen X β = 0
    · exact Or.inl (by simp [h0, show m ≠ 0 by omega])
    · exact Or.inr (by rw [x.v182947 k.w482450.w633397 h0, w472461 β x hx])
  simpa using x.w058150 k.w482450.w633397 w255491 hgx

theorem w860739 (k : w032377) (w265582 : w606030) (hca : w270327) [w030724 Ω F] (hB : v696127 L t) (hg : 2 ≤ w236986 Ω F)
    {X : Frame Ω F} {l : Finset F} {w219224 : ℕ} (hcan : w714403 L t X l w219224) (hl : l.Nonempty) (b : w267866 L t)
    {S : w753444 L} {M : w289150 Ω F S} (hP : w740853 X b.1 M ∅) {n : ℕ} (hn : 1 ≤ n) {v : F}
    (w573381 : v ∈ X.R ((3 * n : ℕ) : ℤ) 0) :
    w162444 (fun q : l => q.1) n b.1 v ≤ (max 1 (b.1 t))⁻¹ ^ (w219224 * n) * w460837 X ((3 * n : ℕ) : ℤ) b.1 v := by
  have hM := hP.model
  obtain ⟨-, -, -, w621878, -⟩ := k.form.w382262 L Ω F t hB hg X b S M hM
  have w144612 := w621878 ((3 * n : ℕ) : ℤ) (by omega) v w573381
  set t0 : Ω := if 1 < b.1 t then t else 1 with w846707
  have w522798 : b.1 t0 = max 1 (b.1 t) := by
    by_cases h : 1 < b.1 t
    · simp [w846707, h, h.le]
    · simp [w846707, h, not_lt.1 h]
  have w404111 : t0 ≠ 0 := by
    intro h0
    have := w522798
    rw [h0, map_zero] at this
    exact absurd this.symm (ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _)))
  have w276714 : ∀ V : ValuationSubring F, w165908 b.1 V →
      max 1 (V.valuation (algebraMap Ω F t)) = V.valuation (algebraMap Ω F t0) := by
    intro V hV
    by_cases h : 1 < b.1 t
    · have htne : t ≠ 0 := by
        rintro rfl
        simp at h
      have hinv : algebraMap Ω F t⁻¹ ∈ V := hV _ (by rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ h).le)
      rw [← V.valuation_le_one_iff, map_inv₀, map_inv₀] at hinv
      have h1 : 1 ≤ V.valuation (algebraMap Ω F t) := by
        have w713276 : V.valuation (algebraMap Ω F t) ≠ 0 := by simp [htne]
        exact (inv_le_one₀ (zero_lt_iff.2 w713276)).1 hinv
      simp [w846707, h, h1]
    · have ht : algebraMap Ω F t ∈ V := hV _ (not_lt.1 h)
      rw [← V.valuation_le_one_iff] at ht
      simp [w846707, h, ht]
  have key : ∀ c : Ω, c ≠ 0 → w460837 X ((3 * n : ℕ) : ℤ) b.1 v ≤ b.1 c * max 1 (b.1 t) ^ (w219224 * n) →
      w162444 (fun q : l => q.1) n b.1 v ≤ b.1 c := by
    intro c hc hle
    apply csInf_le (OrderBot.bddBelow _)
    refine ⟨c, hc, rfl, fun V hV => ?_⟩
    obtain ⟨β, hβ⟩ := w265582.centre L Ω F t hB X b S M hM.pre V hV
    have w466561 := hca L Ω F t hB hg X l w219224 hcan b S M ∅ hP β V hβ
    obtain ⟨q, w329053, hqs⟩ := l.exists_mem_eq_sup hl V.valuation
    rw [w276714 V hV, hqs] at w466561
    have w730455 : V.valuation (algebraMap Ω F t0) ≠ 0 := by simp [w404111]
    have w190203 : q ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul] at w466561
      exact pow_ne_zero _ w730455 w466561.symm
    have hg0 : M.gen X β ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_pow (by norm_num), mul_zero] at w466561
      exact pow_ne_zero _ w730455 w466561.symm
    set c1 : Ω := c * t0 ^ (w219224 * n) with hc1
    have w450995 : c1 ≠ 0 := mul_ne_zero hc (pow_ne_zero _ w404111)
    have hw : (c1⁻¹ • v) * M.gen X β ^ (3 * n) ∈ M.v129527 β := by
      refine w056629 k hB hg hM (by omega) ((X.R _ 0).smul_mem _ w573381) (fun i => ?_) β
      simp only [w289150.w393737, smul_div_assoc]
      rw [hM.tow398337.w098248, map_inv₀]
      have h1 : M.w393737 X ((3 * n : ℕ) : ℤ) i v ≤ b.1 c1 := by
        rw [hc1, map_mul, map_pow, w522798]
        exact (w144612 ▸ Finset.le_sup (f := fun i => M.w393737 X ((3 * n : ℕ) : ℤ) i v) (Finset.mem_univ i)).trans hle
      have hb1 : b.1 c1 ≠ 0 := by simp [w450995]
      calc (b.1 c1)⁻¹ * M.v i (v / X.D (M.z i) ^ ((3 * n : ℕ) : ℤ)) ≤ (b.1 c1)⁻¹ * b.1 c1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := inv_mul_cancel₀ hb1
    refine ⟨⟨q, w329053⟩, v / (algebraMap Ω F c * q ^ n), ?_, ?_⟩
    · have ha : v / (algebraMap Ω F c * q ^ n) = ((c1⁻¹ • v) * M.gen X β ^ (3 * n)) *
          (algebraMap Ω F t0 ^ (w219224 * n) / (q * M.gen X β ^ 3) ^ n) := by
        have : algebraMap Ω F t0 ≠ 0 := by simp [w404111]
        have : algebraMap Ω F c ≠ 0 := by simp [hc]
        rw [hc1, Algebra.smul_def, map_inv₀, map_mul, map_pow]
        field_simp
        ring
      rw [ha]
      refine V.mul_mem _ _ (hβ _ hw) ?_
      rw [← V.valuation_le_one_iff, map_div₀, map_pow, map_pow, map_mul, map_pow, w466561, pow_mul]
      exact (div_self (pow_ne_zero _ (pow_ne_zero _ w730455))).le
    · have : algebraMap Ω F c ≠ 0 := by simp [hc]
      rw [Algebra.smul_def]
      field_simp
  by_cases h0 : w460837 X ((3 * n : ℕ) : ℤ) b.1 v = 0
  · rw [h0, mul_zero]
    obtain ⟨c, hc0, hc1⟩ := b.v004010
    by_contra hpos
    rw [not_le] at hpos
    obtain ⟨N, hN⟩ := b.v703727 hpos hc1
    have := key (c ^ N) (pow_ne_zero _ hc0) (by rw [h0]; positivity)
    exact lt_irrefl _ (this.trans_lt hN)
  · have w713276 : (Finset.univ : Finset S.ι).Nonempty := by
      by_contra w713276
      rw [Finset.not_nonempty_iff_eq_empty] at w713276
      exact h0 (by rw [w144612, w713276, Finset.sup_empty]; rfl)
    obtain ⟨i, -, hi⟩ := Finset.univ.exists_mem_eq_sup w713276 fun i => M.w393737 X ((3 * n : ℕ) : ℤ) i v
    obtain ⟨c0, hc0⟩ := hM.group i (v / X.D (M.z i) ^ ((3 * n : ℕ) : ℤ))
    have w834021 : w460837 X ((3 * n : ℕ) : ℤ) b.1 v = b.1 c0 := by rw [w144612, hi, w289150.w393737, hc0]
    have w614570 : c0 ≠ 0 := by
      rintro rfl
      exact h0 (by rw [w834021, map_zero])
    have hT : max 1 (b.1 t) ^ (w219224 * n) ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _)))
    have := key (c0 / t0 ^ (w219224 * n)) (div_ne_zero w614570 (pow_ne_zero _ w404111)) (by
      rw [map_div₀, map_pow, w522798, div_mul_cancel₀ _ hT, w834021])
    rw [map_div₀, map_pow, w522798] at this
    rw [w834021, inv_pow, mul_comm]
    exact this


theorem w702866 {w488808 la Q c a g w219224 : ℝ} (h : ∀ n : ℕ, 1 ≤ n →
    la + (3 * n) * (3 * n - 1) / 2 * w488808 + (3 * n * a + 1 - g) * (w219224 * n) ≤ n ^ 2 / 2 * Q + c * (n + 1)) :
    9 * w488808 + 6 * w219224 * a ≤ Q := by
  by_contra hlt
  rw [not_le] at hlt
  set δ := 9 * w488808 + 6 * w219224 * a - Q with hδ
  have w522544 : 0 < δ := by linarith
  set R := 4 * |c| + 2 * |la| + 3 * |w488808| + 2 * |(1 - g) * w219224| with hR
  obtain ⟨N, hN⟩ := exists_nat_gt (R / δ)
  have h1 := h (N + 1) (by omega)
  push_cast at h1
  set x : ℝ := N + 1 with hx
  have hx1 : 1 ≤ x := by simp [hx]
  have hxR : R < x * δ := by
    rw [div_lt_iff₀ w522544] at hN
    nlinarith
  have key : x ^ 2 * δ ≤ 2 * c * (x + 1) - 2 * la + 3 * x * w488808 - 2 * ((1 - g) * w219224) * x := by
    rw [hδ]; nlinarith
  have hb : 2 * c * (x + 1) - 2 * la + 3 * x * w488808 - 2 * ((1 - g) * w219224) * x ≤ x * R := by
    have e1 : c * (x + 1) ≤ |c| * (2 * x) := by
      have := le_abs_self c
      have := abs_nonneg c
      nlinarith
    have e2 : -la ≤ |la| * x := by
      have := neg_abs_le la
      have := abs_nonneg la
      nlinarith
    have w694113 : x * w488808 ≤ x * |w488808| := mul_le_mul_of_nonneg_left (le_abs_self w488808) (by linarith)
    have w033666 : -(((1 - g) * w219224) * x) ≤ |(1 - g) * w219224| * x := by
      have := neg_abs_le ((1 - g) * w219224)
      nlinarith
    rw [hR]; nlinarith
  nlinarith


theorem w742192 (w265582 : w606030) (hB : v696127 L t) (w544947 : w476863 L t) (j : ℕ) :
    v114827 (fun b : w267866 L t => w553964 ((max 1 (b.1 t))⁻¹ ^ j)) ∧
      v463997 (fun b : w267866 L t => w553964 ((max 1 (b.1 t))⁻¹ ^ j)) = j := by
  obtain ⟨hS, hM, -⟩ := w265582.w607319 L Ω t hB
  have e : (fun b : w267866 L t => w553964 ((max 1 (b.1 t))⁻¹ ^ j)) = (-(j : ℝ)) • fun b : w267866 L t => w553964 (max 1 (b.1 t)) := by
    funext b
    simp only [w814998, w012748, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  refine ⟨?_, by rw [w544947.w327158.smul _ _ hS, hM]; ring⟩
  exact w544947.map₂ (fun x _ => -(j : ℝ) * x) _ _ (by simp) hS hS

theorem w390442 (w544947 : w476863 L t) {V : Type} [AddCommGroup V] [Module Ω V] (ν : w267866 L t → V → ℝ≥0) :
    w180682 ν (⊥ : Submodule Ω V) = 0 := by
  have h : ∀ (r : ℕ) (e : Fin r → V), r = 0 → ∀ w : V → ℝ≥0, w907786 Ω w e = 1 := by
    rintro r e rfl w
    simp [w907786]
  have h0 : (fun b : w267866 L t => w553964 (w907786 Ω (ν b) (v929462 (⊥ : Submodule Ω V)))) = 0 := by
    funext b
    rw [h _ _ (finrank_bot Ω V), w094607]
    rfl
  rw [w180682, h0, w544947.w327158.v665726]

end w403728

open w403728 in
theorem w310985 : w910892 := by
  intro k w265582 hca w844735 w739947 w611627 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE K _ _ _ _ hx B hI C hCX
  set s : E.l → F := fun q => q.1 with hs
  obtain ⟨⟨hs0, w136683⟩, -⟩ := w739947 L Ω F t hB hg ρ r E η ξ hE
  have w484636 : w574403 Ω s = (3 : ℤ) • E.X.K := w136683
  have w824485 := hI.w482450 F E.X.x rfl E.l s hs0
  obtain ⟨hff, w524057⟩ := (w611627 L Ω F t hB hg ρ r E η ξ hE K hx B hI).2
  have w187450 := k.w482450.w350606 Ω F E.X
  set D : ℝ := (finrank Ω⟮E.X.x⟯ F : ℝ)
  set w214124 := v500975 (algebraMap F K ∘ s) with w966046
  have hsym := hI.symm (v892529 K t) w214124
  have w916902 : D * B (w809109 t K E) (w809109 t K E) = (D * B w214124 w214124 - 2 * E.k * (D * B (v892529 K t) w214124)) / 9 := by
    simp only [w809109, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, Rat.smul_def] at w524057 ⊢
    rw [← w966046] at w524057 ⊢
    rw [hsym] at *
    push_cast at w524057 ⊢
    rw [hff] at w524057 ⊢
    ring
  have hfX : D * B (v892529 K t) w214124 = 3 * (2 * w236986 Ω F - 2) := by
    simp only [w809109, map_smul, map_sub, Rat.smul_def] at w524057
    rw [← w966046, hff] at w524057
    push_cast at w524057
    linarith
  have hK : (E.X.K.v957260 : ℝ) = 2 * w236986 Ω F - 2 := by exact_mod_cast w187450
  have w795580 : 0 < (w574403 Ω s).v957260 := by
    rw [w484636, v211053.w276862, w187450]
    have : (2 : ℤ) ≤ w236986 Ω F := by exact_mod_cast hg
    nlinarith
  obtain ⟨c, hc⟩ := w824485.volume w795580
  rw [w916902, hfX]
  suffices h : 9 * C.w488808 + 6 * E.k * (2 * w236986 Ω F - 2) ≤ D * B w214124 w214124 by linarith
  refine w702866 (la := C.la) (c := c) (g := w236986 Ω F) fun n hn => ?_
  obtain ⟨w695543, hvol⟩ := hc n
  set m : ℤ := ((3 * n : ℕ) : ℤ) with hm
  have w304552 : (2 : ℤ) ≤ m := by omega
  have w339744 := (k.w439052 L Ω F t hB hg C).2.2 m w304552
  have w428158 := (k.w614348 L Ω F t hB hg C m w304552).1
  simp only [hCX] at w339744 w428158
  have hW : w169090 Ω (n • w574403 Ω s) = E.X.R m 0 := by
    rw [w484636, Frame.R, add_zero, ← natCast_zsmul, smul_smul]
    congr 1
    rw [hm]
    push_cast
    ring_nf
  have hdim := k.w482450.w556807 Ω F (m • E.X.K) (by
    rw [v211053.w276862, w187450]
    have : (2 : ℤ) ≤ w236986 Ω F := by exact_mod_cast hg
    nlinarith)
  rw [v211053.w276862, w187450, ← add_zero (m • E.X.K), ← Frame.R] at hdim
  have hd : (finrank Ω (E.X.R m 0) : ℝ) = 3 * n * (2 * w236986 Ω F - 2) + 1 - w236986 Ω F := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hdim
    push_cast at this
    rw [this, hm]
    push_cast
    ring
  have w544947 := k.w453110 hB
  obtain ⟨w817391, w850081⟩ := w742192 w265582 hB w544947 (E.k * n)
  have hl : E.l.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h =>
    hs0 (funext fun q => absurd q.2 (by simp [h]))
  have hml := (k.w246212.degree L Ω t hB F F F).map_le (C.ν m) (fun b => w162444 s n b.1) LinearMap.id
    (E.X.R m 0) (fun b => (max 1 (b.1 t))⁻¹ ^ (E.k * n)) w428158 (by rw [Submodule.map_id, ← hW]; exact w695543)
    (fun b => pow_pos (inv_pos.2 (lt_of_lt_of_le one_pos (le_max_left _ _))) _) w817391 (fun b v w573381 => by
      obtain ⟨S, M, hP⟩ := (w844735 L Ω F t hB hg ρ r E η ξ hE).1 b
      have := w860739 k w265582 hca hB hg hE.can hl b hP hn w573381
      show w162444 s n b.1 v ≤ _ * w460837 C.X m b.1 v
      rw [hCX]
      exact this)
  rw [Submodule.map_id, LinearMap.ker_id, inf_bot_eq, w390442 w544947, w850081, w339744, hd] at hml
  rw [hW] at hvol
  have w171211 : (m : ℝ) = 3 * n := by rw [hm]; push_cast; ring
  rw [w171211] at hml
  push_cast at hml hvol ⊢
  linarith

end w439130.w893729.v024315
