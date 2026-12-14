module
public import P.M00268
public import P.M10884

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial NumberField Height Module w950109

open w439130.w611278.w462866

private lemma w179097 {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) (f : FinitePlace K → ℝ) :
    ∑ᶠ (w : FinitePlace K) (_ : w ∈ w166436 K S), f w =
      ∑ w ∈ (w566589 (K := K) hS).toFinset, f w :=
  finsum_mem_eq_finite_toFinset_sum f (w566589 hS)

private lemma w594420 {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) {ι : Type} [Finite ι] {l : K} {x : ι → K} (hl : l ≠ 0)
    (hprim : ∀ q ∈ S, w391889 q (fun i => l * x i)) :
    w870403 S l = -w416462 S x := by
  have key : ∀ w ∈ (w566589 (K := K) hS).toFinset,
      Real.log (w l) = -Real.log (⨆ i, w (x i)) := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := (Set.Finite.mem_toFinset _).mp hw
    have h1 := w350617 (hprim q hq) w hqw
    simp only [map_mul] at h1
    rw [← Real.mul_iSup_of_nonneg (apply_nonneg w l)] at h1
    have hpos : 0 < w l := FinitePlace.pos_iff.mpr hl
    have h2 : (⨆ i, w (x i)) = (w l)⁻¹ := eq_inv_of_mul_eq_one_right h1
    rw [h2, Real.log_inv, neg_neg]
  unfold w870403 w416462
  rw [w179097 hS, w179097 hS, Finset.sum_congr rfl key,
    Finset.sum_neg_distrib]

private lemma w142668 {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) {ι : Type} [Finite ι] {l G : K} {W : ι → K} (hl : l ≠ 0)
    (hG : G ≠ 0) (k : ℕ) (hprim : ∀ q ∈ S, w391889 q (fun i => l ^ k * W i / G)) :
    w870403 S G = k * w870403 S l + w416462 S W := by
  have key : ∀ w ∈ (w566589 (K := K) hS).toFinset,
      Real.log (w G) = k * Real.log (w l) + Real.log (⨆ i, w (W i)) := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := (Set.Finite.mem_toFinset _).mp hw
    have h1 := w350617 (hprim q hq) w hqw
    have w268925 : 0 < w G := FinitePlace.pos_iff.mpr hG
    have w159769 : 0 < w l := FinitePlace.pos_iff.mpr hl
    have h3 : ∀ i, w (l ^ k * W i / G) = (w l ^ k * (w G)⁻¹) * w (W i) := by
      intro i
      rw [map_div₀, map_mul, map_pow]
      ring
    simp only [h3] at h1
    rw [← Real.mul_iSup_of_nonneg (by positivity)] at h1
    have h4 : (⨆ i, w (W i)) = w G / w l ^ k := by
      field_simp at h1 ⊢
      linarith
    rw [h4, Real.log_div w268925.ne' (by positivity), Real.log_pow]
    ring
  unfold w870403 w416462
  rw [w179097 hS, w179097 hS, w179097 hS,
    Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.mul_sum]

private lemma w745368 {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι] {G : K}
    {W : ι → K} {B : ℝ} (hG : G ≠ 0) (hb : ∀ v : InfinitePlace K, ∀ i, v (W i / G) ≤ Real.exp B)
    (hpos : ∀ v : InfinitePlace K, ∃ i, 0 < v (W i)) :
    w908832 W ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (v G) + B * finrank ℚ K := by
  have key : ∀ v : InfinitePlace K,
      (v.mult : ℝ) * Real.log (⨆ i, v (W i)) ≤ (v.mult : ℝ) * Real.log (v G) + v.mult * B := by
    intro v
    obtain ⟨i₀, hi₀⟩ := hpos v
    have w268925 : 0 < v G := v.pos_iff.mpr hG
    have hbdd : BddAbove (Set.range fun i => v (W i)) := (Set.finite_range _).bddAbove
    have hsup : 0 < ⨆ i, v (W i) := lt_of_lt_of_le hi₀ (le_ciSup hbdd i₀)
    have hle : (⨆ i, v (W i)) ≤ v G * Real.exp B := by
      have : Nonempty ι := ⟨i₀⟩
      refine ciSup_le fun i => ?_
      have := hb v i
      rw [map_div₀, div_le_iff₀ w268925] at this
      linarith
    have := Real.log_le_log hsup hle
    rw [Real.log_mul w268925.ne' (Real.exp_pos B).ne', Real.log_exp] at this
    have hm : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
    nlinarith
  unfold w908832
  calc ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (⨆ i, v (W i))
      ≤ ∑ v : InfinitePlace K, ((v.mult : ℝ) * Real.log (v G) + v.mult * B) :=
        Finset.sum_le_sum fun v _ => key v
    _ = _ := by
      have w387345 : (∑ v : InfinitePlace K, (v.mult : ℝ)) = finrank ℚ K := by
        exact_mod_cast InfinitePlace.sum_mult_eq
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, w387345]
      ring

private lemma w494256 {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι]
    {x : ι → K} {B : ℝ} (w800715 : ∀ v : InfinitePlace K, ∃ i, Real.exp (-B) ≤ v (x i)) :
    -B * finrank ℚ K ≤ w908832 x := by
  have key : ∀ v : InfinitePlace K, (v.mult : ℝ) * -B ≤ (v.mult : ℝ) * Real.log (⨆ i, v (x i)) := by
    intro v
    obtain ⟨i₀, hi₀⟩ := w800715 v
    have hbdd : BddAbove (Set.range fun i => v (x i)) := (Set.finite_range _).bddAbove
    have h1 : Real.exp (-B) ≤ ⨆ i, v (x i) := hi₀.trans (le_ciSup hbdd i₀)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  unfold w908832
  have w387345 : (∑ v : InfinitePlace K, (v.mult : ℝ)) = finrank ℚ K := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  calc -B * finrank ℚ K = ∑ v : InfinitePlace K, (v.mult : ℝ) * -B := by
        rw [← Finset.sum_mul, w387345]
        ring
    _ ≤ _ := Finset.sum_le_sum fun v _ => key v

private lemma w808612 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {A A' P Q P' Q' R : ℚ}
    (hA : A ≠ 0) (hA' : A' ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0) (hP' : P' ≠ 0) (hQ' : Q' ≠ 0)
    (hR : R ≠ 0) (a' k m₁ m₂ : ℕ) :
    w368743 S (A ^ a' * (P * Q) ^ k * R ^ m₁ / (A' ^ a' * (P' * Q') ^ k * R ^ m₂)) =
      a' * w368743 S A + k * (w368743 S P + w368743 S Q) + m₁ * w368743 S R -
        (a' * w368743 S A' + k * (w368743 S P' + w368743 S Q') + m₂ * w368743 S R) := by
  have hPQ := mul_ne_zero hP hQ
  have hPQ' := mul_ne_zero hP' hQ'
  rw [w948381 hS (by positivity) (by positivity), w546764 hS (by positivity) (by positivity),
    w546764 hS (by positivity) (by positivity), w546764 hS (by positivity) (by positivity),
    w546764 hS (by positivity) (by positivity), w867465 hS hA, w867465 hS hA',
    w867465 hS hPQ, w867465 hS hPQ', w867465 hS hR, w867465 hS hR, w546764 hS hP hQ,
    w546764 hS hP' hQ']

private lemma w988839
    {a a' g e k m B ℓ d d₀ d' r ln hW hT δ w250134 w675311 w667938 w756613 w632775 w409063 w872761 w988704 X : ℝ}
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hg : 0 ≤ g) (he : 0 ≤ e) (hB : 0 ≤ B) (hℓ : 0 ≤ ℓ)
    (hd₀ : 0 < d₀) (hr : 1 ≤ r) (hdr : d' = d₀ * r) (w266264 : d' ≤ d) (w220522 : d₀ ≤ d) (hrd : r ≤ d)
    (hX : X = a' * ln + g * a * (w250134 + w675311) + (m - (a * (e - g * k) + 1)) * -(-w409063) -
      (a' * w872761 + g * a * (w988704 + -(k * -w409063 + w756613)) + m * -(-w409063)))
    (hSC : -d₀ * B * d' ≤ w250134) (w456188 : w667938 ≤ w675311 + B * d') (w351374 : hW = w667938 + w756613)
    (w143621 : r * hT = w632775 + w409063) (hAx : -B * d' ≤ w632775) (w084969 : w872761 ≤ ℓ)
    (w463295 : w988704 ≤ r * (δ + 2 * ℓ)) :
    a' * ln + a * d' * (g * (hW / d') - e * (hT / d₀) - g * (δ / d₀)) - d' * (hT / d₀) -
      ((g * d * (d + 1) + e * d + d) * B + (2 * g * d + 1) * ℓ) * (a + a' + 1) ≤ X := by
  have hd' : 0 < d' := by
    rw [hdr]
    exact mul_pos hd₀ (by linarith)
  have w579870 : 0 ≤ d := by linarith
  have w976843 : 0 ≤ d₀ := hd₀.le
  have hr0 : 0 ≤ r := by linarith
  have w453976 : 0 ≤ d' := hd'.le
  have hga : 0 ≤ g * a := by positivity
  have hae : 0 ≤ a * e + 1 := by positivity
  have w047994 := mul_le_mul_of_nonneg_left hSC hga
  have w260135 : g * a * (hW - B * d') ≤ g * a * (w675311 + w756613) := mul_le_mul_of_nonneg_left (by linarith) hga
  have w645496 : (a * e + 1) * w409063 ≤ (a * e + 1) * (r * hT + B * d') :=
    mul_le_mul_of_nonneg_left (by linarith) hae
  have w239012 := mul_le_mul_of_nonneg_left w084969 ha'
  have w210908 := mul_le_mul_of_nonneg_left w463295 hga
  have hL : a * d' * (g * (hW / d') - e * (hT / d₀) - g * (δ / d₀)) - d' * (hT / d₀) =
      a * g * hW - a * e * r * hT - a * g * r * δ - r * hT := by
    rw [hdr]
    field_simp
  have w413276 : g * a * (d₀ * B * d') ≤ g * a * (d * B * d) := by gcongr
  have w475732 : g * a * (B * d') ≤ g * a * (B * d) := by gcongr
  have w565278 : (a * e + 1) * (B * d') ≤ (a * e + 1) * (B * d) := by gcongr
  have w904834 : g * a * (r * (2 * ℓ)) ≤ g * a * (d * (2 * ℓ)) := by gcongr
  have w966260 : 0 ≤ g * d * (d + 1) * B * (a' + 1) := by positivity
  have N2 : 0 ≤ e * d * B * (a' + 1) := by positivity
  have w447294 : 0 ≤ d * B * (a + a') := by positivity
  have w677466 : 0 ≤ 2 * g * d * ℓ * (a' + 1) := by positivity
  have w502376 : 0 ≤ ℓ * (a + 1) := by positivity
  rw [hX]
  linarith [w047994, w260135, w645496, w239012, w210908, w413276, w475732, w565278, w904834, w966260, N2, w447294, w677466, w502376, hL]

private theorem w558829 (𝒞 : Cone) (g e d : ℕ) (K C₀ : ℝ) (c₀ : ℕ) (a₀ : 𝒞.θ)
    (α : 𝒞.A) (a a' : ℕ)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (t : 𝒞.θ → L) (y : 𝒞.η → L') (D w557457 : w950109 𝒞 L L') (n w253057 : ℤ) (S : Finset ℕ)
    (w926297 : 𝒞.w846342 d K a₀ α t y) (hD : D.v806643 g t y)
    (w826361 : D.w439252 C₀ t y) (hS : ∀ q ∈ S, q.Prime) (hout : D.w392824 S n t y)
    (hn : 0 < n) (w868476 : w557457.v806643 g t y) (hprim : w557457.w985714 S c₀ t y) (hnS : 0 < w253057)
    (w107972 : ∀ q ∈ S, padicValInt q w253057 ≤ padicValNat q c₀) :
    (a' : ℝ) * Real.log n + a * finrank ℚ L' * (g * (logHeight
        (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) / finrank ℚ L') - e * w256841 t -
        g * (Real.log |(discr L : ℝ)| / finrank ℚ L)) - finrank ℚ L' * w256841 t -
        (((g * d * (d + 1) + e * d + d : ℕ) : ℝ) * |C₀| +
          ((2 * g * d + 1 : ℕ) : ℝ) * Real.log (c₀ + 1)) * (a + a' + 1) ≤
      Real.log (w642414 S (w467481 D w557457 n w253057 g e a a').num) := by
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  obtain ⟨w223204, -, -, -, w846707, ⟨f₀, hf₀⟩, -⟩ := w926297
  obtain ⟨-, w465303, hDs, w536993, -⟩ := hD
  obtain ⟨-, w699552, w961691, w903318, -⟩ := w868476
  obtain ⟨-, -, -, w010222, w252782, w938359, -⟩ := w826361
  obtain ⟨w007513, -, w003795⟩ := hprim
  have hB : 0 ≤ |C₀| := abs_nonneg C₀
  have w748992 : Real.exp (-|C₀|) ≤ Real.exp (-C₀) :=
    Real.exp_le_exp.mpr (neg_le_neg (le_abs_self C₀))
  have w481044 : Real.exp C₀ ≤ Real.exp |C₀| := Real.exp_le_exp.mpr (le_abs_self C₀)
  have hℓ : 0 ≤ Real.log ((c₀ : ℝ) + 1) :=
    Real.log_nonneg (by have := c₀.cast_nonneg (α := ℝ); linarith)
  have hd₀ : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hr1 : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast Module.finrank_pos
  have w835883 : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hdr : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ L L').symm
  have w266264 : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast w223204
  have w220522 : (finrank ℚ L : ℝ) ≤ d := by nlinarith
  have hrd : (finrank L L' : ℝ) ≤ d := by nlinarith
  have w387345 : (∑ v : InfinitePlace L', (v.mult : ℝ)) = finrank ℚ L' := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have w193650 :
      algebraMap L L' (Polynomial.aeval D.w456816 (Polynomial.derivative (minpoly ℚ D.w456816))) ≠ 0 :=
    (map_ne_zero _).mpr (w896689 _)
  have w702422 :
      algebraMap L L' (Polynomial.aeval w557457.w456816 (Polynomial.derivative (minpoly ℚ w557457.w456816))) ≠ 0 :=
    (map_ne_zero _).mpr (w896689 _)
  have w437587 : algebraMap L L' (w557457.s / D.s) ≠ 0 := (map_ne_zero _).mpr (div_ne_zero w961691 hDs)
  have w167635 : ∀ (E : w950109 𝒞 L L') (i : 𝒞.θ),
      E.v779970 t y (Sum.inl i) = algebraMap L L' (E.s * t i) := fun _ _ => rfl
  have hW : ∀ (E : w950109 𝒞 L L') (f : 𝒞.Φ), aeval (E.v779970 t y) (𝒞.W f) =
      algebraMap L L' E.s ^ 𝒞.k₁ * aeval (𝒞.w071940 t y) (𝒞.W f) :=
    fun E f => w946248 𝒞 E.s t y f
  have hsS : algebraMap L L' w557457.s = algebraMap L L' (w557457.s / D.s) * algebraMap L L' D.s := by
    rw [← map_mul, div_mul_cancel₀ _ hDs]
  have hxS : (fun i => w557457.v779970 t y (Sum.inl i)) =
      fun i => algebraMap L L' (w557457.s / D.s) * D.v779970 t y (Sum.inl i) := by
    funext i
    rw [w167635, w167635, map_mul, map_mul, hsS, mul_assoc]
  have w034748 : w557457.omega t y = fun f =>
      algebraMap L L' (w557457.s / D.s) ^ 𝒞.k₁ * aeval (D.v779970 t y) (𝒞.W f) / w557457.G := by
    funext f
    simp only [w950109.omega]
    rw [hW, hW, hsS, mul_pow, mul_assoc]
  have w605702 : w870403 S (algebraMap L L' (w557457.s / D.s)) =
      -w416462 S (fun i => D.v779970 t y (Sum.inl i)) :=
    w594420 hS w437587 fun q hq => by
      have := (w003795 q hq).1
      rw [hxS] at this
      exact this
  have w707638 : w870403 S w557457.G = 𝒞.k₁ * w870403 S (algebraMap L L' (w557457.s / D.s)) +
      w416462 S (fun f => aeval (D.v779970 t y) (𝒞.W f)) :=
    w142668 hS w437587 w903318 𝒞.k₁ fun q hq => by
      have := (w003795 q hq).2.2.2
      rw [w034748] at this
      exact this
  have w997734 : ∀ w : FinitePlace L', w ∉ w166436 L' S →
      ∃ q, q.Prime ∧ q ∉ S ∧ (q : 𝓞 L') ∈ w.maximalIdeal.asIdeal := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := w425685 w
    exact ⟨q, hq, fun w569101 => hw ⟨q, w569101, hqw⟩, hqw⟩
  have w215457 : ∀ w : FinitePlace L', w ∉ w166436 L' S →
      w (algebraMap L L' (Polynomial.aeval D.w456816 (Polynomial.derivative (minpoly ℚ D.w456816)))) = 1 := by
    intro w hw
    obtain ⟨q, hq, w569101, hqw⟩ := w997734 w hw
    exact (w804644 w _).mpr ((hout.2 q hq w569101).1 w.maximalIdeal hqw).1
  have w909262 : ∀ w : FinitePlace L', w ∉ w166436 L' S → w D.G = 1 := by
    intro w hw
    obtain ⟨q, hq, w569101, hqw⟩ := w997734 w hw
    exact (w804644 w _).mpr ((hout.2 q hq w569101).1 w.maximalIdeal hqw).2
  have w660798 : ∀ w : FinitePlace L', w ∉ w166436 L' S →
      ⨆ i, w (D.v779970 t y (Sum.inl i)) = 1 := by
    intro w hw
    obtain ⟨q, hq, w569101, hqw⟩ := w997734 w hw
    exact w350617 (hout.2 q hq w569101).2.1 w hqw
  have w709229 : ∀ w : FinitePlace L', w ∉ w166436 L' S →
      ⨆ f, w (aeval (D.v779970 t y) (𝒞.W f)) = 1 := by
    intro w hw
    obtain ⟨q, hq, w569101, hqw⟩ := w997734 w hw
    exact w350617 (hout.2 q hq w569101).2.2.2 w hqw
  have w837337 : (fun i => D.v779970 t y (Sum.inl i)) ≠ 0 := by
    intro h
    have := congrFun h a₀
    simp [w167635, hDs, w846707] at this
  have w722438 : (fun f => aeval (D.v779970 t y) (𝒞.W f)) ≠ 0 := by
    intro h
    have := congrFun h f₀
    simp [hW, hDs, hf₀] at this
  have hhx : logHeight (fun i => D.v779970 t y (Sum.inl i)) = finrank L L' * logHeight t := by
    simp only [w167635]
    exact w637235 hDs t
  have w187950 : logHeight (fun f => aeval (D.v779970 t y) (𝒞.W f)) =
      logHeight (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) := by
    have : (fun f => aeval (D.v779970 t y) (𝒞.W f)) =
        (algebraMap L L' D.s ^ 𝒞.k₁) • (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) := by
      funext f
      rw [hW]
      rfl
    rw [this, logHeight_smul_eq_logHeight _ (pow_ne_zero _ ((map_ne_zero _).mpr hDs))]
  have w143621 := w738849 hS w837337 w660798
  have w351374 := w738849 hS w722438 w709229
  have w246726 : ∀ (v : InfinitePlace L') (z : L'), v z = ‖v.embedding z‖ :=
    fun v z => (InfinitePlace.norm_embedding_eq v z).symm
  have w364969 : -|C₀| * finrank ℚ L' ≤ w908832 (fun i => D.v779970 t y (Sum.inl i)) :=
    w494256 fun v => by
      obtain ⟨i, hi⟩ := (w252782 v.embedding).1
      exact ⟨i, by rw [w246726]; exact w748992.trans hi⟩
  have w394466 : w908832 (fun f => aeval (D.v779970 t y) (𝒞.W f)) ≤
      ∑ v : InfinitePlace L', (v.mult : ℝ) * Real.log (v D.G) + |C₀| * finrank ℚ L' := by
    refine w745368 w536993 (fun v f => ?_) (fun v => ?_)
    · rw [w246726]
      exact ((w938359 v.embedding).2 f).trans w481044
    · obtain ⟨f, hf⟩ := (w938359 v.embedding).1
      refine ⟨f, ?_⟩
      have h1 : 0 < v (D.omega t y f) := by
        rw [w246726]
        exact lt_of_lt_of_le (Real.exp_pos _) hf
      simp only [w950109.omega, map_div₀] at h1
      by_contra hle
      have h0 : v (aeval (D.v779970 t y) (𝒞.W f)) = 0 :=
        le_antisymm (not_lt.mp hle) (apply_nonneg _ _)
      rw [h0, zero_div] at h1
      exact lt_irrefl _ h1
  have w260478 : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-|C₀|) ≤ ‖φ D.w456816 - ψ D.w456816‖ :=
    fun φ ψ h => w748992.trans (w010222 φ ψ h)
  have w393291 : -(finrank ℚ L : ℝ) * |C₀| * finrank ℚ L' ≤ ∑ v : InfinitePlace L', (v.mult : ℝ) *
      Real.log (v (algebraMap L L'
        (Polynomial.aeval D.w456816 (Polynomial.derivative (minpoly ℚ D.w456816))))) := by
    calc -(finrank ℚ L : ℝ) * |C₀| * finrank ℚ L' =
          ∑ v : InfinitePlace L', (v.mult : ℝ) * (-(finrank ℚ L : ℝ) * |C₀|) := by
          rw [← Finset.sum_mul, w387345]
          ring
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          (w229675 hB w465303 w260478 v) (Nat.cast_nonneg _)
  have w565725 := w230838 hS w193650
  rw [w766150 hS w193650 w215457, neg_neg] at w565725
  have w900672 := w230838 hS w536993
  rw [w766150 hS w536993 w909262, neg_neg] at w900672
  have w360773 := w488113 (L' := L') hS w699552 w007513
  have w681936 := w230838 hS w903318
  have w218144 := w230838 hS w437587
  have hon := w311285 hS hn hout.1
  have w571675 := w679580 hS hnS w107972
  have w854924 := w808612 hS (A := (n : ℚ)) (A' := (w253057 : ℚ)) (by exact_mod_cast hn.ne')
    (by exact_mod_cast hnS.ne') (Algebra.norm_ne_zero_iff.mpr w193650)
    (Algebra.norm_ne_zero_iff.mpr w536993) (Algebra.norm_ne_zero_iff.mpr w702422)
    (Algebra.norm_ne_zero_iff.mpr w903318) (Algebra.norm_ne_zero_iff.mpr w437587) a' (g * a)
    (-(w546809 (𝒞 := 𝒞) g e a)).toNat (w546809 (𝒞 := 𝒞) g e a).toNat
  have hX : w467481 D w557457 n w253057 g e a a' = (n : ℚ) ^ a' * (Algebra.norm ℚ
      (algebraMap L L' (Polynomial.aeval D.w456816 (Polynomial.derivative (minpoly ℚ D.w456816)))) *
      Algebra.norm ℚ D.G) ^ (g * a) * Algebra.norm ℚ (algebraMap L L' (w557457.s / D.s)) ^
      (-(w546809 (𝒞 := 𝒞) g e a)).toNat / ((w253057 : ℚ) ^ a' * (Algebra.norm ℚ
      (algebraMap L L' (Polynomial.aeval w557457.w456816 (Polynomial.derivative (minpoly ℚ w557457.w456816)))) *
      Algebra.norm ℚ w557457.G) ^ (g * a) * Algebra.norm ℚ (algebraMap L L' (w557457.s / D.s)) ^
      (w546809 (𝒞 := 𝒞) g e a).toNat) := by
    simp only [w467481, w950109.w354676, map_mul]
  rw [← hX] at w854924
  have w966046 : w467481 D w557457 n w253057 g e a a' ≠ 0 := by
    rw [hX]
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr w193650
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr w536993
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr w702422
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr w903318
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr w437587
    have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have : (w253057 : ℚ) ≠ 0 := by exact_mod_cast hnS.ne'
    positivity
  have hu := w367757 hS w966046
  have hm : (((-(w546809 (𝒞 := 𝒞) g e a)).toNat : ℕ) : ℝ) =
      (((w546809 (𝒞 := 𝒞) g e a).toNat : ℕ) : ℝ) - (a * ((e : ℝ) - g * 𝒞.k₁) + 1) := by
    generalize hw : w546809 (𝒞 := 𝒞) g e a = w
    have w447218 : (w : ℝ) = a * ((e : ℝ) - g * 𝒞.k₁) + 1 := by
      rw [← hw, w546809]
      push_cast
      ring
    have h := Int.toNat_sub_toNat_neg (-w)
    rw [neg_neg] at h
    have h' : (((-w).toNat : ℕ) : ℝ) - ((w.toNat : ℕ) : ℝ) = -(w : ℝ) := by exact_mod_cast h
    linarith
  rw [hm, Nat.cast_mul, hon, w681936, w707638, w218144, w605702, w565725, w900672] at w854924
  refine le_trans ?_ hu
  push_cast
  exact w988839 (Nat.cast_nonneg a) (Nat.cast_nonneg a') (Nat.cast_nonneg g)
    (Nat.cast_nonneg e) hB hℓ hd₀ hr1 hdr w266264 w220522 hrd w854924 w393291 w394466 (w187950.symm.trans w351374)
    (hhx.symm.trans w143621) w364969 w571675 w360773


def w451969 (N c₀ : ℕ) : ℕ := (N * N * (N + 1) + N * N + N) * N + (2 * N * N + 1) * c₀

theorem w457187 : Primrec₂ w451969 := by
  have hN : Primrec fun x : ℕ × ℕ => x.1 := Primrec.fst
  have hc : Primrec fun x : ℕ × ℕ => x.2 := Primrec.snd
  have hNN : Primrec fun x : ℕ × ℕ => x.1 * x.1 := Primrec.nat_mul.comp hN hN
  have h1 : Primrec fun x : ℕ × ℕ => x.1 * x.1 * (x.1 + 1) :=
    Primrec.nat_mul.comp hNN (Primrec.nat_add.comp hN (Primrec.const 1))
  have h2 : Primrec fun x : ℕ × ℕ => (x.1 * x.1 * (x.1 + 1) + x.1 * x.1 + x.1) * x.1 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_add.comp h1 hNN) hN) hN
  have h3 : Primrec fun x : ℕ × ℕ => (2 * x.1 * x.1 + 1) * x.2 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hN) hN) (Primrec.const 1)) hc
  exact Primrec.nat_add.comp h2 h3

private lemma w211509 {N g e d C₀ c₀ : ℕ} (hg : g ≤ N) (he : e ≤ N)
    (hd : d ≤ N) (hC₀ : C₀ ≤ N) :
    ((g * d * (d + 1) + e * d + d : ℕ) : ℝ) * |(C₀ : ℝ)| +
        ((2 * g * d + 1 : ℕ) : ℝ) * Real.log (c₀ + 1) ≤ w451969 N c₀ := by
  have w463900 : Real.log ((c₀ : ℝ) + 1) ≤ c₀ := by
    have := Real.log_le_sub_one_of_pos (x := (c₀ : ℝ) + 1) (by positivity)
    linarith
  have w823810 : 0 ≤ Real.log ((c₀ : ℝ) + 1) :=
    Real.log_nonneg (by have := c₀.cast_nonneg (α := ℝ); linarith)
  have hA : g * d * (d + 1) + e * d + d ≤ N * N * (N + 1) + N * N + N := by gcongr
  have hB : 2 * g * d + 1 ≤ 2 * N * N + 1 := by gcongr
  have hA' : ((g * d * (d + 1) + e * d + d : ℕ) : ℝ) ≤ ((N * N * (N + 1) + N * N + N : ℕ) : ℝ) := by
    exact_mod_cast hA
  have hB' : ((2 * g * d + 1 : ℕ) : ℝ) ≤ ((2 * N * N + 1 : ℕ) : ℝ) := by exact_mod_cast hB
  have hC' : (C₀ : ℝ) ≤ N := by exact_mod_cast hC₀
  rw [abs_of_nonneg (Nat.cast_nonneg C₀)]
  unfold w451969
  push_cast at hA' hB' ⊢
  have h1 := mul_le_mul hA' hC' (Nat.cast_nonneg _) (by positivity)
  have h2 := mul_le_mul hB' w463900 w823810 (by positivity)
  linarith

theorem w674963 : w538890 := by
  refine ⟨w451969, w457187.to_comp, ?_⟩
  intro 𝒞 N g e d K C₀ c₀ a₀ α _ hg he hd _ hC₀ a a' _ L L' _ _ _ _ _ t y D w557457 n w253057 S w926297 hD
    w826361 hS hout hn w868476 hprim hnS w107972
  refine le_trans ?_ (w558829 𝒞 g e d K C₀ c₀ a₀ α a a' L L' t y D w557457 n w253057 S w926297
    hD w826361 hS hout hn w868476 hprim hnS w107972)
  have hle := w211509 (c₀ := c₀) hg he hd hC₀
  have hpos : (0 : ℝ) ≤ a + a' + 1 := by positivity
  have := mul_le_mul_of_nonneg_right hle hpos
  linarith

end w439130.w611278
