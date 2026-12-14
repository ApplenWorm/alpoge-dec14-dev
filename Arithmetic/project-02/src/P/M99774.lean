import P.M58238

noncomputable section

namespace w439130.w285463.v861911



namespace w392773
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain

theorem v674953 {F : Type} [Field F] [NumberField F] (l : HeightOneSpectrum (𝓞 F)) (a : F) :
    a ∈ (l.valuation F).valuationSubring ↔ FinitePlace.mk l a ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  rw [NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff]
  exact HeightOneSpectrum.one_lt_absNorm_nnreal l

theorem w789496 (G : w037467) {F : Type} [Field F] [NumberField F] (C : w285463 F)
    (x : C.v294081) {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : C.w392824 S) :
    (⟨C, x, ∅, by simp, by simp⟩ : Pair F).w392824 S := fun l hl => by
  have := ((G.w971740 F C x (FinitePlace.mk l) _ (v674953 l)).1).mp (hS l hl)
  simpa [Pair.w127933] using this

theorem w439381 {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) ∧ 0 ≤ Real.log |(discr F : ℝ)| := by
  refine ⟨Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _, ?_⟩
  rw [← Int.cast_abs]
  exact Real.log_intCast_nonneg _

theorem w470068 {E : Type} [Field E] [NumberField E] (G : MvPolynomial (Fin 2) E) :
    0 ≤ w338772 G :=
  Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _

theorem v578396 {D X Y w551701 q e f d A w858269 c c' δ m k ε : ℝ} (hm : 0 < m) (hk : 1 ≤ k) (hε : 0 < ε)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (he : 0 ≤ e) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (w029106 : 0 ≤ f)
    (hfd : f ≤ d) (hq : q = e * f) (hPG : w551701 ≤ A * X + A * Y + A)
    (w943137 : δ * c * max A 0 ≤ ε * m / 2)
    (key : m * D ≤ k * (m * e * ((1 + ε / 2) * X + (1 + ε / 2) * Y + w858269)) +
      δ * (c * (e * w551701 + q)) + c' * q) :
    D ≤ k * e * ((1 + ε) * X + (1 + ε) * Y +
      (|w858269| + (δ * c * max A 0 + δ * c * d + |c'| * d) / m)) := by
  set A' := max A 0 with hA'
  set R := δ * c * A' + δ * c * d + |c'| * d with hR
  have w671926 : 0 ≤ A' := le_max_right _ _
  have w732227 : A ≤ A' := le_max_left _ _
  have w579870 : 0 ≤ d := w029106.trans hfd
  have w221876 : 0 ≤ R := by positivity
  have w944736 : m * (R / m) = R := mul_div_cancel₀ R hm.ne'
  have w097388 : w551701 ≤ A' * X + A' * Y + A' := by
    have h1 : A * X ≤ A' * X := mul_le_mul_of_nonneg_right w732227 hX
    have h2 : A * Y ≤ A' * Y := mul_le_mul_of_nonneg_right w732227 hY
    linarith
  have w970780 : 0 ≤ δ * c * e := by positivity
  have w459039 : δ * c * e * w551701 ≤ δ * c * e * (A' * X + A' * Y + A') :=
    mul_le_mul_of_nonneg_left w097388 w970780
  have w146431 : q ≤ e * d := hq ▸ mul_le_mul_of_nonneg_left hfd he
  have w190203 : 0 ≤ q := hq ▸ mul_nonneg he w029106
  have w367924 : δ * c * q ≤ δ * c * (e * d) := mul_le_mul_of_nonneg_left w146431 (by positivity)
  have w931733 : c' * q ≤ |c'| * (e * d) :=
    (mul_le_mul_of_nonneg_right (le_abs_self c') w190203).trans
      (mul_le_mul_of_nonneg_left w146431 (abs_nonneg _))
  have w421781 : k * m * e * w858269 ≤ k * m * e * |w858269| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  have hexy : 0 ≤ e * (X + Y) := by positivity
  have w255218 : δ * c * A' * (e * (X + Y)) ≤ ε * m / 2 * (e * (X + Y)) :=
    mul_le_mul_of_nonneg_right w943137 hexy
  have w582384 : 0 ≤ ε * m / 2 * (e * (X + Y)) := by positivity
  have w590838 : ε * m / 2 * (e * (X + Y)) ≤ k * (ε * m / 2 * (e * (X + Y))) :=
    le_mul_of_one_le_left w582384 hk
  have w735868 : e * R ≤ k * (e * R) := le_mul_of_one_le_left (by positivity) hk
  refine le_of_mul_le_mul_left ?_ hm
  have hgoal : m * (k * e * ((1 + ε) * X + (1 + ε) * Y + (|w858269| + R / m))) =
      k * m * e * ((1 + ε) * X + (1 + ε) * Y) + k * m * e * |w858269| + k * e * (m * (R / m)) := by
    ring
  rw [hgoal, w944736]
  nlinarith [key, w459039, w367924, w931733, w421781, w255218, w590838, w735868]

end w392773

theorem w392773 : w406847 := by
  intro hG w095606 hCB w807590 g w618489 hSP Φ ν ν' s r k hgen hfin hk hpres d ε hε
  obtain ⟨n, A, hA⟩ := hSP d
  obtain ⟨m, hm, M, c, N, w521530⟩ := w807590 Φ ν ν' s r k n hgen hfin hpres
  set δ : ℝ := ε * m / (2 * (c * max A 0 + 1)) with w930953
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hden : 0 < 2 * ((c : ℝ) * max A 0 + 1) := by positivity
  have w944736 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hδ : 0 < δ := div_pos (mul_pos hε w944736) hden
  have w943137 : δ * c * max A 0 ≤ ε * m / 2 := by
    have h1 : δ * (2 * ((c : ℝ) * max A 0 + 1)) = ε * m := div_mul_cancel₀ _ hden.ne'
    nlinarith [h1, hδ.le]
  obtain ⟨c', hc'⟩ := hCB m k M N δ hm hδ
  obtain ⟨w858269, hB0⟩ := w618489 d (ε / 2) (by positivity)
  refine ⟨|w858269| + (δ * c * max A 0 + δ * c * d + |c'| * d) / m, ?_⟩
  intro F E _ _ _ _ _ C x C' p x' S t i a b hd hg hS hbc hx hpb ha hb
  obtain ⟨z, G, w382856, hPG⟩ := hA F C S hd hg hS
  obtain ⟨z', G', w494528, w097388⟩ := w095606 F E C C' p n z G hbc w382856
  let φ : Φ.w233111 E := ⟨C', t, i, hpb⟩
  have hcell := w521530 E φ x' z' G' a b w494528 ha hb
  have hcan := hB0 F E ⟨C, x, ∅, by simp, by simp⟩ C' p x' S hd hg rfl
    (by simp [Pair.v838020]) hbc hx (w392773.w789496 hG C x hS) m hm
  have hT : p ⁻¹' (((∅ : Finset C.X)) : Set C.X) = ∅ := by simp
  rw [hT] at hcan
  have hH : 0 ≤ (c : ℝ) * (w338772 G' + Module.finrank ℚ E) :=
    mul_nonneg hc0 (add_nonneg (w392773.w470068 G') (Nat.cast_nonneg _))
  have key := hc' E C' x' ν ν' a b _ _ ha.1 hb.1 hH hcell hcan
  obtain ⟨hX, hY⟩ := w392773.w439381 S
  have w125541 : (Module.finrank ℚ E : ℝ) = Module.finrank F E * Module.finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  rw [w097388, w125541] at key
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold bound at hPG key ⊢
  exact w392773.v578396 (q := Module.finrank F E * Module.finrank ℚ F) w944736 w578897 hε hX hY
    (Nat.cast_nonneg _) hc0 hδ.le (Nat.cast_nonneg _) (by exact_mod_cast hd) rfl hPG w943137
    key

end w439130.w285463.v861911
