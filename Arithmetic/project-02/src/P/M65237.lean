import P.M58238
import P.M70414

namespace w439130.w285463.v296206.v287062
open Polynomial IntermediateField KaehlerDifferential
variable {F K : Type} [Field F] [Field K] [Algebra F K] {u : K} {W W' : ValuationSubring K}

theorem w713358 (o : Over F W) (h : u ∈ W) (p : F[X]) : aeval u p ∈ W := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a => rw [aeval_monomial]; exact mul_mem (o a) (pow_mem h n)

theorem w083515 {f : K} : W.valuation f = 1 ↔ f ≠ 0 ∧ f ∈ W ∧ f⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_inv₀]
  refine ⟨fun h => ⟨by rintro rfl; simp at h, h.le, by simp [h]⟩, fun ⟨h0, h1, h2⟩ => ?_⟩
  exact le_antisymm h1 ((inv_le_one₀ (by simpa [zero_lt_iff] using h0)).1 h2)

theorem w154774 (o : Over F W) {a : F} (h : a ≠ 0) : W.valuation (algebraMap F K a) = 1 :=
  w083515.2 ⟨by simpa using h, o a, by simpa using o a⁻¹⟩

theorem w602033 {f : K} (h : W.valuation f < 1) : f ∈ W := (W.valuation_le_one_iff _).1 h.le

theorem w688817 {f : K} (h : f ∉ W) : W.valuation f⁻¹ < 1 := by
  rw [← W.valuation_le_one_iff, not_le] at h
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ h

theorem v863220 {f g : K} (h : W.valuation f ≤ W.valuation g) : f / g ∈ W := by
  rw [← W.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ h zero_le

theorem w623899 (hu : F⟮u⟯ = ⊤) (a : F) : F⟮u - algebraMap F K a⟯ = ⊤ := by
  rw [eq_top_iff, ← hu, adjoin_simple_le_iff]
  simpa using add_mem (mem_adjoin_simple_self F (u - algebraMap F K a)) (IntermediateField.algebraMap_mem _ a)

theorem w660410 (hu : F⟮u⟯ = ⊤) : F⟮u⁻¹⟯ = ⊤ := by
  rw [eq_top_iff, ← hu, adjoin_simple_le_iff]
  simpa using inv_mem (mem_adjoin_simple_self F u⁻¹)

theorem w348245 (hu : F⟮u⟯ = ⊤) (o : Over F W) (h : u ∈ W) {f : K} (hf : f ∈ W) :
    ∃ p q : F[X], W.valuation (aeval u q) = 1 ∧ f = aeval u p / aeval u q := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff F f).1 (hu ▸ mem_top)
  by_cases hs : aeval u s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  obtain ⟨p, q, c, hc, rfl, rfl⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' r s (by rintro rfl; simp at hs)
  rw [map_mul, mul_eq_zero, not_or] at hs
  rw [map_mul, map_mul, mul_div_mul_left _ _ hs.1] at hf ⊢
  refine ⟨p, q, ?_, rfl⟩
  obtain ⟨a, b, hab⟩ := hc.isCoprime
  have e := congrArg (aeval u) hab
  simp only [map_add, map_mul, map_one] at e
  refine w083515.2 ⟨hs.2, w713358 o h q, ?_⟩
  have : (aeval u q)⁻¹ = aeval u a * (aeval u p / aeval u q) + aeval u b := by
    have := hs.2
    field_simp
    linear_combination -e
  rw [this]
  exact add_mem (mul_mem (w713358 o h a) hf) (w713358 o h b)

theorem v701206 (o : Over F W) (h : u ∈ W) (p : F[X]) :
    W.valuation (aeval u p - algebraMap F K (p.coeff 0)) ≤ W.valuation u := by
  have e := congrArg (aeval u) (X_mul_divX_add p)
  simp only [map_add, map_mul, aeval_X, aeval_C] at e
  rw [← e, add_sub_cancel_right, map_mul]
  exact mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (w713358 o h _))

theorem w626910 (o : Over F W) (h : W.valuation u < 1) (p : F[X]) :
    W.valuation (aeval u p) = 1 ↔ p.coeff 0 ≠ 0 := by
  have e := (v701206 o (w602033 h) p).trans_lt h
  refine ⟨fun h1 h0 => by simp [h0, h1] at e, fun h0 => ?_⟩
  rw [← w154774 o h0] at e ⊢
  exact Valuation.map_eq_of_sub_lt _ e

theorem w405995 (hu : F⟮u⟯ = ⊤) (o : Over F W) (h : W.valuation u < 1) {f : K} (hf : W.valuation f < 1) :
    W.valuation f ≤ W.valuation u := by
  obtain ⟨p, q, hq, rfl⟩ := w348245 hu o (w602033 h) (w602033 hf)
  rw [map_div₀, hq, div_one] at hf ⊢
  have h0 : p.coeff 0 = 0 := by_contra fun h0 => hf.ne ((w626910 o h p).2 h0)
  simpa [h0] using v701206 o (w602033 h) p

theorem w741303 (hu : F⟮u⟯ = ⊤) (o : Over F W) (o' : Over F W') (h : u ∈ W) (h' : u ∈ W')
    (H : ∀ q : F[X], W.valuation (aeval u q) = 1 → W'.valuation (aeval u q) = 1) : W ≤ W' := by
  intro f hf
  obtain ⟨p, q, hq, rfl⟩ := w348245 hu o h hf
  exact v863220 (by rw [H q hq, W'.valuation_le_one_iff]; exact w713358 o' h' p)

theorem v633342 (hu : F⟮u⟯ = ⊤) (o : Over F W) (o' : Over F W') (h : W.valuation u < 1) (h' : W'.valuation u < 1) :
    W = W' :=
  le_antisymm (w741303 hu o o' (w602033 h) (w602033 h') fun q e => (w626910 o' h' q).2 ((w626910 o h q).1 e))
    (w741303 hu o' o (w602033 h') (w602033 h) fun q e => (w626910 o h q).2 ((w626910 o' h' q).1 e))

theorem v485645 (hu : F⟮u⟯ = ⊤) (o : Over F W) (h : W.valuation u < 1) : W ∈ w683356 F K := by
  refine ⟨o, fun f hf => ?_⟩
  obtain ⟨p, q, hq, rfl⟩ := w348245 hu o (w602033 h) hf
  have h0 := (w626910 o h q).1 hq
  refine ⟨p.coeff 0 / q.coeff 0, ?_⟩
  have e := (v701206 o (w602033 h) (p - C (p.coeff 0 / q.coeff 0) * q)).trans_lt h
  rw [div_sub' (w083515.1 hq).1, map_div₀, hq, div_one, mul_comm]
  simpa [h0] using e

theorem v187407 (hu : F⟮u⟯ = ⊤) (o : Over F W) (h : u ∈ W) {f : K} (hf : f ∈ W) : ∃ e ∈ W, D F K f = e • D F K u := by
  obtain ⟨p, q, hq, rfl⟩ := w348245 hu o h hf
  refine ⟨(aeval u q)⁻¹ ^ 2 * (aeval u q * aeval u (derivative p) - aeval u p * aeval u (derivative q)),
    mul_mem (pow_mem (w083515.1 hq).2.2 _) (sub_mem (mul_mem (w713358 o h _) (w713358 o h _))
      (mul_mem (w713358 o h _) (w713358 o h _))), ?_⟩
  rw [Derivation.leibniz_div, Derivation.comp_aeval_eq, Derivation.comp_aeval_eq, mul_smul, sub_smul, mul_smul,
    mul_smul]

theorem w382262 (hu : F⟮u⟯ = ⊤) (o : Over F W) (h : u ∈ W) (h0 : D F K u ≠ 0) (s : K) :
    s • D F K u ∈ w334086 F (W : Set K) ↔ s ∈ W := by
  refine ⟨fun hs => ?_, fun hs => Submodule.subset_span ⟨s, hs, u, h, rfl⟩⟩
  suffices H : ∀ ω ∈ w334086 F (W : Set K), ∃ e ∈ W, ω = e • D F K u by
    obtain ⟨e, he, H⟩ := H _ hs
    rwa [smul_left_injective K h0 H]
  intro ω hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, f, hf, rfl⟩ := hx
    obtain ⟨e, he, H⟩ := v187407 hu o h hf
    exact ⟨c * e, mul_mem hc he, by rw [H, mul_smul]⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e, he, rfl⟩ := hx
    obtain ⟨e', w681963, rfl⟩ := hy
    exact ⟨e + e', add_mem he w681963, by rw [add_smul]⟩
  | smul a x _ hx =>
    obtain ⟨e, he, rfl⟩ := hx
    exact ⟨algebraMap F K a * e, mul_mem (o a) he, by rw [mul_smul, algebraMap_smul]⟩

theorem v371670 (hu : F⟮u⟯ = ⊤) (o : Over F W) (h : u ∈ W) {t τ c : K} (ht : D F K t ≠ 0)
    (e : D F K t = τ • D F K u) (hc : c ≠ 0) (H : ∀ s : K, s • D F K t ∈ w334086 F (W : Set K) ↔ s / c ∈ W) :
    W.valuation (c * τ) = 1 := by
  have h0 : D F K u ≠ 0 := fun h => ht (by rw [e, h, smul_zero])
  have h1 : τ ≠ 0 := fun h => ht (by rw [e, h, zero_smul])
  simp only [e, ← mul_smul, w382262 hu o h h0] at H
  refine w083515.2 ⟨mul_ne_zero hc h1, (H c).2 (by simp [hc]), ?_⟩
  rw [mul_inv_rev, ← div_eq_mul_inv]
  exact (H _).1 (by simp [h1])

theorem v455516 {w : K} (hu : F⟮u⟯ = ⊤) (hw : F⟮w⟯ = ⊤) (o : Over F W) (o' : Over F W') (h1 : W.valuation u < 1)
    (h2 : W.valuation w < 1) (h3 : W'.valuation u⁻¹ < 1) (h4 : W'.valuation w⁻¹ < 1) (V : ValuationSubring K)
    (v : Over F V) : u / w ∈ V := by
  by_cases a : V.valuation w < 1
  · obtain rfl := v633342 hw v o a h2
    exact v863220 (w405995 hw v h2 h1)
  by_cases b : u ∈ V
  · exact v863220 (((V.valuation_le_one_iff _).2 b).trans (not_lt.1 a))
  obtain rfl := v633342 (w660410 hu) v o' (w688817 b) h3
  simpa [div_eq_mul_inv, mul_comm] using v863220 (w405995 (w660410 hu) v h3 h4)

theorem w402103 (o : Over F W) (p : F[X]) :
    W.valuation (aeval u p) ≤ max 1 (W.valuation u) ^ p.natDegree := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (o _))).trans
    ((pow_le_pow_left' (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))))

def w948751 (F : Type) [Field F] [Algebra F K] (u : K) (W W' : ValuationSubring K) : Prop := ∃ m > 0, ∃ g : K,
  (∀ V, Over F V → V.valuation g ≤ max 1 (V.valuation u) ^ m) ∧ W.valuation g = max 1 (W.valuation u) ^ m ∧
    W'.valuation g ≠ max 1 (W'.valuation u) ^ m

theorem w812613 (hu : F⟮u⟯ = ⊤) (o : Over F W) (o' : Over F W') (h : u ∈ W) (n : ¬ W ≤ W') :
    w948751 F u W W' := by
  have h1 := max_eq_left ((W.valuation_le_one_iff _).2 h)
  by_cases h' : u ∈ W'
  · have := mt (w741303 hu o o' h h') n
    push Not at this
    obtain ⟨q, hq, hq'⟩ := this
    refine ⟨q.natDegree + 1, by omega, aeval u q, fun V v => (w402103 v q).trans
      (pow_le_pow_right₀ (le_max_left _ _) (by omega)), by rw [h1, one_pow, hq], ?_⟩
    rwa [max_eq_left ((W'.valuation_le_one_iff _).2 h'), one_pow]
  · rw [← W'.valuation_le_one_iff, not_le] at h'
    exact ⟨1, one_pos, 1, fun V _ => by simp, by simp [h1], by simpa [max_eq_right h'.le] using h'.ne⟩

theorem v305510 (hu : F⟮u⟯ = ⊤) (o : Over F W) (o' : Over F W') (n : ¬ W ≤ W') : w948751 F u W W' := by
  by_cases h : u ∈ W
  · exact w812613 hu o o' h n
  have h0 : u ≠ 0 := by rintro rfl; exact h (zero_mem _)
  obtain ⟨m, hm, g, h1, h2, h3⟩ := w812613 (w660410 hu) o o' (w602033 (w688817 h)) n
  have v0 : ∀ V : ValuationSubring K, V.valuation u ≠ 0 := fun V => by simpa using h0
  have e : ∀ V : ValuationSubring K, max 1 (V.valuation u) = V.valuation u * max 1 (V.valuation u⁻¹) := fun V => by
    rw [mul_max, mul_one, map_inv₀, mul_inv_cancel₀ (v0 V), max_comm]
  refine ⟨m, hm, u ^ m * g, fun V v => ?_, ?_, ?_⟩ <;> rw [e, map_mul, map_pow, mul_pow]
  · exact mul_le_mul' le_rfl (h1 V v)
  · rw [h2]
  · exact fun H => h3 (mul_left_cancel₀ (pow_ne_zero _ (v0 _)) H)

def v395425 (u : K) : Fin 3 → K := ![u, u - 1, u⁻¹]

theorem w863333 (hu : F⟮u⟯ = ⊤) (k : Fin 3) : F⟮v395425 u k⟯ = ⊤ := by
  fin_cases k
  exacts [hu, by simpa [v395425] using w623899 hu 1, w660410 hu]

theorem w893497 (h0 : u ≠ 0) (h : u ∈ W) : ¬ W.valuation u⁻¹ < 1 := by
  rw [map_inv₀, not_lt]
  exact (one_le_inv₀ (by simpa [zero_lt_iff] using h0)).2 ((W.valuation_le_one_iff _).2 h)

theorem w560302 (o : Over F W) {a b : F} (h : W.valuation (u - algebraMap F K a) < 1)
    (h' : W.valuation (u - algebraMap F K b) < 1) : a = b := by
  have e := W.valuation.map_sub_lt h' h
  rw [sub_sub_sub_cancel_left, ← map_sub] at e
  exact by_contra fun n => e.ne (w154774 o (sub_ne_zero.2 n))

theorem w106613 (o : Over F W) {a : F} (h : W.valuation (u - algebraMap F K a) < 1) : u ∈ W := by
  simpa using add_mem (w602033 h) (o a)

theorem w817975 (o : Over F W) (h0 : u ≠ 0) {a : F} (a0 : a ≠ 0) (a1 : a ≠ 1)
    (h : W.valuation (u - algebraMap F K a) < 1) (k : Fin 3) : ¬ W.valuation (v395425 u k) < 1 := fun e => by
  fin_cases k
  exacts [a0 (w560302 o h (by simpa [v395425] using e)), a1 (w560302 o h (by simpa [v395425] using e)),
    w893497 h0 (w106613 o h) e]

theorem w673578 (o : Over F W) (h0 : u ≠ 0) {j k : Fin 3} (h : W.valuation (v395425 u j) < 1)
    (h' : W.valuation (v395425 u k) < 1) : j = k := by
  have a : W.valuation u < 1 → W.valuation (u - 1) < 1 → False := fun e e' =>
    zero_ne_one (w560302 (u := u) o (a := 0) (b := 1) (by simpa using e) (by simpa using e'))
  have b : W.valuation u < 1 → W.valuation u⁻¹ < 1 → False := fun e => w893497 h0 (w602033 e)
  have c : W.valuation (u - 1) < 1 → W.valuation u⁻¹ < 1 → False := fun e =>
    w893497 h0 (w106613 o (a := 1) (by simpa using e))
  fin_cases j <;> fin_cases k
  exacts [rfl, (a h h').elim, (b h h').elim, (a h' h).elim, rfl, (c h h').elim, (b h' h).elim, (c h' h).elim, rfl]

theorem w177947 {f : K} (h : f ∈ W) (n : ¬ W.valuation f < 1) : W.valuation f = 1 :=
  le_antisymm ((W.valuation_le_one_iff _).2 h) (not_lt.1 n)

def w164579 (u f : K) (W : ValuationSubring K) : Prop := f ∈ W ∧ ((∃ k, W.valuation (v395425 u k) < 1) →
  W.valuation f < 1) ∧ ∀ b ∈ W, ((∃ k, W.valuation (v395425 u k) < 1) → W.valuation b < 1) → b / f ∈ W

theorem w646781 (hu : F⟮u⟯ = ⊤) (o : Over F W) (h0 : u ≠ 0) (h : u ∈ W) : w164579 u (u * (u - 1)) W := by
  have h1 := sub_mem h (one_mem W)
  have a : W.valuation u < 1 → W.valuation (u - 1) = 1 := fun e =>
    w177947 h1 fun e' => absurd (w673578 (j := 0) (k := 1) o h0 e e') (by decide)
  have b : W.valuation (u - 1) < 1 → W.valuation u = 1 := fun e' =>
    w177947 h fun e => absurd (w673578 (j := 0) (k := 1) o h0 e e') (by decide)
  refine ⟨mul_mem h h1, fun ⟨k, e⟩ => ?_, fun f hf H => v863220 ?_⟩ <;> rw [map_mul]
  · fin_cases k
    exacts [by rw [a e, mul_one]; exact e, by rw [b e, one_mul]; exact e, (w893497 h0 h e).elim]
  · by_cases e : W.valuation u < 1
    · rw [a e, mul_one]
      exact w405995 hu o e (H ⟨0, e⟩)
    rw [w177947 h e, one_mul]
    by_cases e' : W.valuation (u - 1) < 1
    · exact w405995 (w863333 hu 1) o e' (H ⟨1, e'⟩)
    · rwa [w177947 h1 e', W.valuation_le_one_iff]

theorem w252325 (hu : F⟮u⟯ = ⊤) (o : Over F W) (h0 : u ≠ 0) (h : u⁻¹ ∈ W) (h1 : W.valuation (1 - u⁻¹) = 1) :
    w164579 u u⁻¹ W ∧ (u ∈ W → W.valuation (u⁻¹ / (u * (u - 1))) = 1) := by
  have a : W.valuation (u - 1) = W.valuation u := by
    rw [show u - 1 = u * (1 - u⁻¹) by field_simp, map_mul, h1, mul_one]
  have b : ¬ W.valuation u < 1 := by simpa using w893497 (inv_ne_zero h0) h
  refine ⟨⟨h, fun ⟨k, e⟩ => ?_, fun f hf H => v863220 ?_⟩, fun m => by simp [a, w177947 m b]⟩
  · fin_cases k
    exacts [(b e).elim, (b (a ▸ e)).elim, e]
  · by_cases e : W.valuation u⁻¹ < 1
    · exact w405995 (w660410 hu) o e (H ⟨2, e⟩)
    · rwa [w177947 h e, W.valuation_le_one_iff]

open Classical in
theorem w405928 (hu : F⟮u⟯ = ⊤) (o : Over F W) (h0 : u ≠ 0) (h1 : u - 1 ≠ 0) {t τ c : K} (ht : D F K t ≠ 0)
    (e : D F K t = τ • D F K u) (hc : c ≠ 0) (H : ∀ s : K, s • D F K t ∈ w334086 F (W : Set K) ↔ s / c ∈ W) :
    W.valuation (c / if u ∈ W then u * (u - 1) else u⁻¹) =
      W.valuation (τ * (u * (u - 1)))⁻¹ * max 1 (W.valuation u) := by
  have h2 : τ ≠ 0 := fun h => ht (by rw [e, h, zero_smul])
  split_ifs with h
  · rw [max_eq_left ((W.valuation_le_one_iff _).2 h), ← v371670 hu o h ht e hc H, ← map_mul]
    congr 1
    field_simp
  · have d := (D F K).leibniz_inv u⁻¹
    rw [inv_inv] at d
    have g := v371670 (w660410 hu) o (w602033 (w688817 h)) ht (by rw [e, d, ← mul_smul]) hc H
    rw [max_eq_right (not_le.1 (mt (W.valuation_le_one_iff _).1 h)).le, ← map_mul,
      show c / u⁻¹ = -(c * (τ * -u ^ 2) * (1 - u⁻¹) * ((τ * (u * (u - 1)))⁻¹ * u)) by field_simp,
      Valuation.map_neg, map_mul, map_mul, g, W.valuation.map_one_sub_of_lt (w688817 h), one_mul, one_mul]

end w439130.w285463.v296206.v287062
