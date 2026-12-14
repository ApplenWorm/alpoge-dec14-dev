import P.M11548
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

namespace w824666

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem w549455 {S : w753444 L} {β : S.w931005} (h : β ∉ S.v259673) : S.w224517 β = β := by
  by_contra h'
  exact h (by simpa [w753444.v259673] using h')

theorem w093545 {S : w753444 L} {β : S.w931005} (h : β ∈ S.v259673) : S.w224517 β ∈ S.v259673 := by
  simp only [w753444.v259673, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h ⊢
  rw [S.w460929]
  exact Ne.symm h

theorem w072013 {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : w753444 L} {M : w289150 Ω F S} (hM : w887255 X b M)
    {β : S.w931005} (h : β ∈ S.v259673) : M.gen X (S.w224517 β) = -M.gen X β := by
  obtain ⟨c, hc, -, hpq⟩ := (hM.par β).2.2 h
  have hp : M.par β ≠ 0 := fun hp => hc (by simpa [hp] using hpq.symm)
  have hq : M.par (S.w224517 β) ≠ 0 := fun hq => hc (by simpa [hq] using hpq.symm)
  have hD : M.par β * X.D (M.par (S.w224517 β)) + M.par (S.w224517 β) * X.D (M.par β) = 0 := by
    have e := X.D.leibniz (M.par β) (M.par (S.w224517 β))
    rw [hpq, X.D.map_algebraMap, smul_eq_mul, smul_eq_mul] at e
    exact e.symm
  simp only [w289150.gen, h, w093545 h, ↓reduceIte]
  by_cases hd : X.D (M.par β) = 0
  · have hd' : X.D (M.par (S.w224517 β)) = 0 := by
      rw [hd, mul_zero, add_zero] at hD
      exact (mul_eq_zero.1 hD).resolve_left hp
    simp [hd, hd']
  · have hd' : X.D (M.par (S.w224517 β)) ≠ 0 := fun hd' => by
      rw [hd', mul_zero, zero_add] at hD
      exact (mul_eq_zero.1 hD).elim hq hd
    rw [eq_neg_iff_add_eq_zero, div_add_div _ _ hd' hd, div_eq_zero_iff]
    left
    linear_combination hD

theorem w056789 {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : w753444 L} {M : w289150 Ω F S} (hM : w887255 X b M)
    (β : S.w931005) (x : F) : M.v (S.w224517 β).1 (x / M.gen X (S.w224517 β)) = M.v (S.w224517 β).1 (x / M.gen X β) := by
  by_cases h : β ∈ S.v259673
  · rw [w072013 hM h, div_neg, Valuation.map_neg]
  · rw [w549455 h]

theorem w494408 {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : w753444 L} {M : w289150 Ω F S} (hM : w887255 X b M)
    (i : S.ι) (c : Ω) (x : F) : M.v i (algebraMap Ω F c * x) = b c * M.v i x := by
  rw [map_mul, hM.ext]

theorem w457133 {x : ℝ≥0} (h : 0 < w553964 x) : x < 1 := by
  have hx : x ≠ 0 := by rintro rfl; simp [w553964] at h
  have hl : Real.log x < 0 := by simp only [w553964] at h; linarith
  exact_mod_cast (Real.log_neg_iff (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hx))).1 hl

theorem w558110 {x : ℝ≥0} (h : w553964 x < 0) : 1 < x := by
  have hx : x ≠ 0 := by rintro rfl; simp [w553964] at h
  have hl : 0 < Real.log x := by simp only [w553964] at h; linarith
  by_contra hle
  push Not at hle
  have := Real.log_nonpos (NNReal.coe_nonneg x) (by exact_mod_cast hle)
  linarith

theorem w734311 (k : w032377) {t : Ω} (hB : v696127 L t) (b : w267866 L t) (d : Derivation ℤ Ω Ω) (hd : d t = 1)
    (hL : ∀ c, d (algebraMap L Ω c) = 0) :
    ∃ c : L, ∀ x, b.1 (((t - algebraMap L Ω c) • d) x) ≤ b.1 x := by
  have key : ∀ (c : L) (u : Ω), u ≠ 0 → b.1 u < 1 → b.1 (((t - algebraMap L Ω c) • d) u) ≤ b.1 u →
      ∃ c : L, ∀ x, b.1 (((t - algebraMap L Ω c) • d) x) ≤ b.1 x := fun c u hu hu1 hdu =>
    ⟨c, (k.w566341 L Ω t hB b _ u (fun c' => ⟨0, by simp [Derivation.smul_apply, hL]⟩) hu hu1 hdu).1⟩
  rcases b.2.2 with h | ⟨c, h⟩
  · have ht : 1 < b.1 t := w558110 (by rw [h]; norm_num)
    have w846707 : t ≠ 0 := by rintro rfl; simp at ht
    refine key 0 t⁻¹ (inv_ne_zero w846707) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ ht) (le_of_eq ?_)
    rw [Derivation.smul_apply, Derivation.leibniz_inv, hd, map_zero, sub_zero, smul_eq_mul, smul_eq_mul, mul_one,
      pow_two, mul_neg, ← mul_assoc, mul_inv_cancel₀ w846707, one_mul, Valuation.map_neg]
  · have hu1 : b.1 (t - algebraMap L Ω c) < 1 := w457133 (by rw [h]; norm_num)
    have hu0 : t - algebraMap L Ω c ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h
      simp [w553964] at h
    refine key c _ hu0 hu1 (le_of_eq ?_)
    rw [Derivation.smul_apply, map_sub, hd, hL, sub_zero, smul_eq_mul, mul_one]

theorem w293984 [w030724 Ω F] (hC : w325526) (y : w877358 Ω F) {a g : F} (h : y.v494659 (y.v121985 g) a) :
    a / g ∈ y.R := by
  by_cases hg : g = 0
  · simp [hg]
  · exact (v759039 y.R hg).1 ((w530153 hC y hg).2 h)

theorem w563830 {ρ : ℕ} (T φ w464246 ad f₀ gen : F) (κ hh lam f : Fin ρ → F) :
    ((f₀ - φ + ∑ j, T * κ j * (lam j - f j)) - (f₀ - ∑ j, T * κ j * f j)) / gen =
      (T * w464246 / ad - φ) / gen - T * ((w464246 / ad - ∑ j, κ j * hh j) / gen) -
        ∑ j, T * κ j * ((hh j - lam j) / gen) := by
  have h1 : ∑ j, T * κ j * (lam j - f j) = ∑ j, T * κ j * lam j - ∑ j, T * κ j * f j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ j, T * κ j * ((hh j - lam j) / gen) = (∑ j, T * κ j * hh j - ∑ j, T * κ j * lam j) / gen := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : T * ((w464246 / ad - ∑ j, κ j * hh j) / gen) = (T * w464246 / ad - ∑ j, T * κ j * hh j) / gen := by
    rw [show ∑ j, T * κ j * hh j = T * ∑ j, κ j * hh j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
    ring
  rw [h1, h2, h3]
  ring

theorem w687028 {ρ : ℕ} (T w464246 ad f₀ gen : F) (κ lam f : Fin ρ → F) :
    T * (∑ j, κ j * lam j - w464246 / ad) / gen =
      ((f₀ - T * w464246 / ad + ∑ j, T * κ j * (lam j - f j)) - (f₀ - ∑ j, T * κ j * f j)) / gen := by
  have h1 : ∑ j, T * κ j * (lam j - f j) = ∑ j, T * κ j * lam j - ∑ j, T * κ j * f j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h4 : T * ∑ j, κ j * lam j = ∑ j, T * κ j * lam j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, mul_sub, h4]
  ring

theorem w238659 {ρ : ℕ} (x y z : F) (c l : Fin ρ → F) :
    (x - y + ∑ j, c j * l j) / z = -((y - x) / z) + ∑ j, c j * (l j / z) := by
  rw [add_div, Finset.sum_div]
  simp only [mul_div_assoc]
  ring

end w824666

open w824666 in
theorem w241206 : w560640 := by
  intro k w265582 hR hK L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF
  have hM := hP.model
  obtain ⟨d0, w921892, w615045, w103622⟩ := hE.lift
  obtain ⟨c, hc⟩ := w734311 k hB b d0 w921892 w615045
  refine ⟨c, ?_⟩
  set τ := t - algebraMap L Ω c
  have hlift : w076961 (τ • d0) (τ • E.a) := fun x => by
    rw [Derivation.smul_apply, Derivation.smul_apply, w103622 x, Algebra.smul_def, smul_eq_mul, map_mul]
  obtain ⟨-, θ, hθ, -⟩ := k.pairing Ω F E.X
  have hmem : ∀ j, η j ∈ E.X.R 2 0 := fun j => by
    rw [← hE.span]
    exact Submodule.subset_span ⟨j, rfl⟩
  have w099518 : ∀ j, w076561 E.X (τ • E.a) (η j) = τ * E.κ j := fun j => by
    rw [show w076561 E.X (τ • E.a) (η j) = θ (τ • d0) ⟨η j, hmem j⟩ from hθ _ _ hlift ⟨η j, hmem j⟩,
      hE.pair j, show w076561 E.X E.a (η j) = θ d0 ⟨η j, hmem j⟩ from hθ _ _ w103622 ⟨η j, hmem j⟩,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
  obtain ⟨C, hC⟩ := k.family L Ω F t hB E.X
  have w937357 : ∀ j, b.1 (τ * E.κ j) ≤ w460837 E.X 2 b.1 (η j) := fun j => by
    have h := k.w030228 L Ω F t hB hg C b (τ • d0) (τ • E.a) hlift (.inl hc) (η j) (by rw [hC]; exact hmem j)
    rw [← w099518 j]
    simpa only [v861911.ν, hC] using h
  have hwb : ∀ j, w j ≠ 0 ∧ b.1 (w j) ≤ 1 := fun j => by
    by_cases h : ∃ β ∈ P, io β = j
    · obtain ⟨β, hβ, rfl⟩ := h
      obtain ⟨c', hc', hb', hpq⟩ := (hM.par β).2.2 (hP.sub hβ)
      have e := (algebraMap Ω F).injective ((hA.width β hβ).symm.trans hpq)
      rw [e]
      exact ⟨hc', hb'.le⟩
    · push Not at h
      rw [hA.one j h]
      simp
  have w621878 : ∀ j, w460837 E.X 2 b.1 (η j) = b.1 (w j) := fun j => by
    have h := hA.on (Pi.single j (w j) : Fin ρ → Ω)
    have hs : ∑ i, (Pi.single j (w j) : Fin ρ → Ω) i • (w i)⁻¹ • η i = η j := by
      rw [Fintype.sum_eq_single j (fun i hi => by simp [hi]), Pi.single_eq_same, smul_smul,
        mul_inv_cancel₀ (hwb j).1, one_smul]
    have hsup : (Finset.univ.sup fun i => b.1 ((Pi.single j (w j) : Fin ρ → Ω) i)) = b.1 (w j) := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
      · by_cases hi : i = j
        · subst hi
          simp
        · simp [hi]
      · simpa using Finset.le_sup (f := fun i => b.1 ((Pi.single j (w j) : Fin ρ → Ω) i)) (Finset.mem_univ j)
    rw [← hs, ← hsup]
    exact h
  have hbase : ∀ j, b.1 (τ * E.κ j) ≤ b.1 (w j) := fun j => (w937357 j).trans_eq (w621878 j)
  have hcj : ∀ j, b.1 (τ * E.κ j) ≤ 1 := fun j => (hbase j).trans (hwb j).2
  obtain ⟨⟨f₀, hf₀⟩, hloc⟩ := hK L Ω F t hB E.X b S M hM.pre (τ • d0) (τ • E.a) hlift hc
  have w472461 : ∀ β y, M.Over y β → y.v121985 (M.gen E.X β) = E.X.K y :=
    (k.form.w382262 L Ω F t hB hg E.X b S M hM).2.1
  obtain ⟨g, w799495⟩ : ∃ g : F, g = f₀ - ∑ j, algebraMap Ω F τ * algebraMap Ω F (E.κ j) * f j := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : S.w931005 → F, ∀ β, g' β = f₀ - (τ • E.a) (M.par β) / E.X.D (M.par β) +
      ∑ j, algebraMap Ω F τ * algebraMap Ω F (E.κ j) * (lam β j - f j) := ⟨_, fun _ => rfl⟩
  have hy : ∀ β y, M.Over y β → (g' β - g) / M.gen E.X β ∈ y.R := by
    intro β y hyo
    have hK1 := (k.w482450.w130204 Ω F y _).2 ((hloc β).1 y hyo)
    rw [show (τ • E.a) y.v901826 = algebraMap Ω F τ * E.a y.v901826 by
      rw [Derivation.smul_apply, Algebra.smul_def]] at hK1
    have hR1 : (E.a y.v901826 / E.X.D y.v901826 - ∑ j, algebraMap Ω F (E.κ j) * E.v674267 y.R j) / M.gen E.X β ∈ y.R := by
      apply w293984 k.w482450 y
      rw [w472461 β y hyo]
      simpa only [Algebra.smul_def] using hE.reg y
    have w203289 : ∀ j, (E.v674267 y.R j - lam β j) / M.gen E.X β ∈ y.R := fun j =>
      (k.w482450.w130204 Ω F y _).2 (hF.reg β y hyo j)
    rw [hg' β, w799495, w563830 (algebraMap Ω F τ) _ (E.a y.v901826) (E.X.D y.v901826) f₀ (M.gen E.X β)
      (fun j => algebraMap Ω F (E.κ j)) (E.v674267 y.R) (lam β) f]
    exact sub_mem (sub_mem hK1 (mul_mem (y.w329091 τ) hR1))
      (sum_mem fun j _ => mul_mem (mul_mem (y.w329091 τ) (y.w329091 _)) (w203289 j))
  have w220495 : ∀ i j (x : F), M.v i x ≤ 1 →
      M.v i (algebraMap Ω F τ * algebraMap Ω F (E.κ j) * x) ≤ 1 := fun i j x hx => by
    rw [← map_mul, w494408 hM]
    exact mul_le_one' (hcj j) hx
  have hv1 : ∀ β, M.v β.1 (g' β / M.gen E.X β) ≤ 1 := fun β => by
    rw [hg' β, w238659]
    refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact (hf₀ β).1) ?_
    exact Valuation.map_sum_le _ fun j _ => w220495 _ j _ (hF.w305471 β j)
  have hgg : ∀ i (x : F), M.v i (x / x) ≤ 1 := fun i x => by
    by_cases hx : x = 0 <;> simp [hx]
  have w291978 : ∀ β, M.v (S.w224517 β).1 (g' β / M.gen E.X β) ≤ 1 := fun β => by
    rw [hg' β, w238659]
    refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact (hf₀ β).2) ?_
    refine Valuation.map_sum_le _ fun j _ => ?_
    have e : lam β j - f j = (lam (S.w224517 β) j - f j) - (if (β ∈ P ∨ S.w224517 β ∈ P) ∧ j = io β then
        M.gen E.X β / (M.par β * M.par (S.w224517 β)) else 0) := by
      rw [hF.w126701 β j]
      ring
    rw [e, sub_div, mul_sub]
    refine Valuation.map_sub_le _ (w220495 _ j _ (by rw [← w056789 hM]; exact hF.w305471 (S.w224517 β) j)) ?_
    split_ifs with w500537
    · have hpp : M.par β * M.par (S.w224517 β) = algebraMap Ω F (w j) := by
        obtain ⟨w010988 | w010988, rfl⟩ := w500537
        · exact hA.width β w010988
        · have e' := hA.width (S.w224517 β) w010988
          rw [S.w460929, hA.w224517, mul_comm] at e'
          exact e'
      rw [hpp, show algebraMap Ω F τ * algebraMap Ω F (E.κ j) * (M.gen E.X β / algebraMap Ω F (w j) / M.gen E.X β) =
          algebraMap Ω F (τ * E.κ j * (w j)⁻¹) * (M.gen E.X β / M.gen E.X β) by
        simp only [map_mul, map_inv₀]
        ring, w494408 hM]
      have hw : b.1 (τ * E.κ j * (w j)⁻¹) ≤ 1 :=
        calc b.1 (τ * E.κ j * (w j)⁻¹) = b.1 (τ * E.κ j) * b.1 (w j)⁻¹ := map_mul _ _ _
          _ ≤ b.1 (w j) * b.1 (w j)⁻¹ := mul_le_mul_of_nonneg_right (hbase j) (by positivity)
          _ = 1 := by rw [← map_mul, mul_inv_cancel₀ (hwb j).1, map_one]
      exact mul_le_one' hw (hgg _ _)
    · simp
  have w315002 : ∀ β, M.v β.1 (g / M.gen E.X β) ≤ 1 :=
    hR L Ω F t hB hg E.X b S M hM P hP g fun β => ⟨g' β, hv1 β, w291978 β, fun y hyo => by
      rw [← neg_sub, neg_div]
      exact (k.w482450.w130204 Ω F y _).1 (neg_mem (hy β y hyo))⟩
  refine ⟨fun j => hcj j, fun β => ?_, fun β o ho => ?_⟩
  · have hX : τ • (∑ j, E.κ j • lam β j - E.a (M.par β) / E.X.D (M.par β)) / M.gen E.X β =
        (g' β - g) / M.gen E.X β := by
      rw [hg' β, w799495]
      simp only [Derivation.smul_apply, Algebra.smul_def]
      exact w687028 _ _ _ _ _ _ _ _
    rw [hX]
    simp only [w289150.v129527, Set.mem_ofPred_eq]
    refine ⟨fun y hyo => (k.w482450.w130204 Ω F y _).1 (hy β y hyo), ?_, ?_⟩ <;> rw [sub_div]
    · exact Valuation.map_sub_le _ (hv1 β) (w315002 β)
    · exact Valuation.map_sub_le _ (w291978 β) (by rw [← w056789 hM]; exact w315002 (S.w224517 β))
  · have h := ((hloc β).2 o ho).1
    convert h using 1
    simp only [Derivation.smul_apply, Algebra.smul_def]
    ring

end w439130.w893729.v024315
