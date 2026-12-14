import P.M97681
import P.M46165

noncomputable section
namespace w439130.w906888
open NumberField Module w439130.w906888.w827852

variable {F : Type} [Field F] [NumberField F]

private lemma w179955 {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G)
    (hb : w824881 b G) (a : 𝓞 F) (ha : a ≠ 0) (D g : ℕ) (hg : 1 ≤ g) (t : Fin (D + 1) → 𝓞 F)
    (w996693 : ℕ → Fin (D + 1) → Bool) (M : ℕ → 𝓞 F) (w646646 : ∀ k, M k ≠ 0) (hdvd : ∀ k, a ∣ M k)
    (w000496 : ∀ k, k < 2 ^ D → M k = (∏ j ∈ Finset.univ.filter (fun j => w996693 k j = true), t j) *
      (g : 𝓞 F) ^ (Finset.univ.filter (fun j => ¬ w996693 k j = true)).card)
    (R X : ℝ) (w502249 : ∀ k (w : InfinitePlace F), w (M k : F) ≤ R * w (M (k + 1) : F))
    (w623877 : ∀ w : InfinitePlace F, 1 ≤ w (M 0 : F))
    (hlast : ∀ w : InfinitePlace F,
      2 * finrank ℚ F * G * w (M (2 ^ D - 1) : F) ≤ X * w (a : F)) (x : 𝓞 F) :
    ∃ (c : Fin (finrank ℚ F) → Finset (Fin (D + 1)) → ℤ) (x₁ : 𝓞 F),
      a * x = ∑ i, v080867 t (c i) * b i + a * x₁ ∧ house (x₁ : F) ≤ X ∧
      ∀ i J, |(c i J : ℝ)| ≤ 2 ^ D * ((4 * finrank ℚ F * max (house ((a * x : 𝓞 F) : F))
        (2 * finrank ℚ F * G * R) + 1) * (g : ℝ) ^ (D + 1)) := by
  classical
  have w152520 : 0 ≤ house ((a * x : 𝓞 F) : F) := house_nonneg _
  have hy : ∀ w : InfinitePlace F,
      w ((a * x : 𝓞 F) : F) ≤ house ((a * x : 𝓞 F) : F) * w (M 0 : F) := by
    intro w
    have h1 := w623877 w
    have h3 := w881864 w ((a * x : 𝓞 F) : F)
    nlinarith
  obtain ⟨n, ρ, w751302, hρ, hn⟩ :=
    w365932 hG hb M w646646 R _ w502249 (a * x) hy (2 ^ D - 1)
  rw [Nat.sub_add_cancel Nat.one_le_two_pow] at w751302
  have w519682 : a ∣ ρ := by
    have : ρ = a * x - ∑ k ∈ Finset.range (2 ^ D), M k * ∑ i, (n k i : 𝓞 F) * b i := by
      rw [w751302]; ring
    rw [this]
    exact dvd_sub (dvd_mul_right a x) (Finset.dvd_sum fun k _ => (hdvd k).mul_right _)
  obtain ⟨x₁, hx₁⟩ := w519682
  refine ⟨fun i J => ∑ k ∈ Finset.range (2 ^ D),
    if J = Finset.univ.filter (fun j => w996693 k j = true) then
      n k i * (g : ℤ) ^ (Finset.univ.filter (fun j => ¬ w996693 k j = true)).card else 0,
    x₁, ?_, ?_, fun i J => ?_⟩
  · have w107972 : ∀ i, v080867 t (fun J => ∑ k ∈ Finset.range (2 ^ D),
        if J = Finset.univ.filter (fun j => w996693 k j = true) then
          n k i * (g : ℤ) ^ (Finset.univ.filter (fun j => ¬ w996693 k j = true)).card else 0) =
        ∑ k ∈ Finset.range (2 ^ D), (n k i : 𝓞 F) * M k := by
      intro i
      simp only [v080867, w733528, Finset.empty_subset, ite_true, Finset.sdiff_empty]
      push_cast
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [w000496 k (Finset.mem_range.mp hk)]
      ring
    simp_rw [w107972]
    rw [← hx₁]
    nth_rw 1 [w751302]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  · apply w220405
    intro w
    have hwa : 0 < w (a : F) := by
      rw [InfinitePlace.pos_iff]; exact_mod_cast ha
    have h1 := hρ w
    have h2 := hlast w
    have w992962 : w (ρ : F) = w (a : F) * w (x₁ : F) := by
      rw [hx₁]; push_cast; exact map_mul w _ _
    rw [w992962] at h1
    exact le_of_mul_le_mul_left (by nlinarith) hwa
  · have hcard : ∀ k, (Finset.univ.filter (fun j : Fin (D + 1) => ¬ w996693 k j = true)).card ≤ D + 1 :=
      fun k => (Finset.card_filter_le _ _).trans (by simp)
    have hg0 : (1 : ℝ) ≤ g := by exact_mod_cast hg
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k ∈ Finset.range (2 ^ D), (4 * finrank ℚ F * max (house ((a * x : 𝓞 F) : F))
          (2 * finrank ℚ F * G * R) + 1) * (g : ℝ) ^ (D + 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · rw [abs_mul, abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ g) _)]
            have h1 := pow_le_pow_right₀ hg0 (hcard k)
            have h3 := hn k i
            have : 0 ≤ (g : ℝ) ^ (Finset.univ.filter (fun j => ¬ w996693 k j = true)).card := by
              positivity
            calc _ ≤ (4 * finrank ℚ F * max (house ((a * x : 𝓞 F) : F))
                  (2 * finrank ℚ F * G * R) + 1) *
                  (g : ℝ) ^ (Finset.univ.filter (fun j => ¬ w996693 k j = true)).card := by gcongr
              _ ≤ _ := by gcongr
          · simp only [abs_zero]
            have : 0 ≤ 4 * (finrank ℚ F : ℝ) * max (house ((a * x : 𝓞 F) : F))
                (2 * finrank ℚ F * G * R) + 1 := by
              have := le_max_left (house ((a * x : 𝓞 F) : F)) (2 * finrank ℚ F * G * R)
              positivity
            positivity
      _ = _ := by simp

private lemma w562369 (G A : ℝ) (hG : 1 ≤ G)
    (hsize : w740804 F + Real.log (2 * G) ≤ A) :
    (1 : ℝ) ≤ finrank ℚ F ∧ 2 * (finrank ℚ F : ℝ) ^ 2 ≤ w640820 F ∧
      6 * w640820 F * G ≤ Real.exp A ∧ 0 ≤ A := by
  have w110546 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have w680299 : 0 ≤ w836812 F := by
    unfold w836812
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    have := NumberField.discr_ne_zero F
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs this
  have w517617 : 2 * (finrank ℚ F : ℝ) ^ 2 ≤ w640820 F := by
    rw [w640820]
    have := Real.one_le_exp_iff.mpr w680299
    nlinarith [sq_nonneg (finrank ℚ F : ℝ)]
  have w989617 : 2 ≤ w640820 F := by nlinarith
  have w439291 : 6 * w640820 F * G ≤ Real.exp A := by
    have h1 : Real.log (3 * w640820 F) + Real.log (2 * G) ≤ A := by
      have : Real.log (3 * w640820 F) ≤ w740804 F := by
        rw [w740804]; linarith
      linarith
    rw [← Real.log_mul (by positivity) (by positivity)] at h1
    have := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (by positivity)] at this
    linarith
  refine ⟨w110546, w517617, w439291, Real.one_le_exp_iff.mp (by nlinarith)⟩

private lemma w735426 (d G μ e H g : ℝ) (D : ℕ) (hd : 1 ≤ d) (hG : 1 ≤ G)
    (hμ : 2 * d ^ 2 ≤ μ) (he : 6 * μ * G ≤ e) (hD : 2 ≤ D) (hg : g ≤ μ * e + 1) (hg1 : 1 ≤ g)
    (hH : 0 ≤ H) :
    2 * d * G * (4 * (μ * e)) ^ (D + 1) ≤ e ^ (10 * D) ∧
      2 ^ D * ((4 * d * max H (2 * d * G * (4 ^ (D + 1) * e)) + 1) * g ^ (D + 1)) ≤
        e ^ (10 * D) * (1 + H) := by
  have w989617 : 2 ≤ μ := by nlinarith
  have he1 : 1 ≤ e := by nlinarith
  have w731842 : 4 ≤ e := by nlinarith
  have w376869 : 4 * (μ * e) ≤ e ^ 2 := by nlinarith
  have w382075 : 2 * d * G ≤ e := by nlinarith
  constructor
  · calc 2 * d * G * (4 * (μ * e)) ^ (D + 1) ≤ e * (e ^ 2) ^ (D + 1) := by gcongr
      _ = e ^ (2 * D + 3) := by ring
      _ ≤ e ^ (10 * D) := pow_le_pow_right₀ he1 (by omega)
  · set R := (4 : ℝ) ^ (D + 1) * e with w758988
    have w405886 : (1 : ℝ) ≤ 4 ^ (D + 1) := one_le_pow₀ (by norm_num)
    have hR1 : 1 ≤ R := by nlinarith
    have hc0 : 1 ≤ 2 * d * G * R := by
      have : 1 ≤ 2 * d * G := by nlinarith
      nlinarith
    have hmax : 4 * d * max H (2 * d * G * R) + 1 ≤ (4 * d * (2 * d * G * R) + 1) * (1 + H) := by
      rcases le_total H (2 * d * G * R) with h | h
      · have hp : 0 ≤ 4 * d * (2 * d * G * R) := by positivity
        rw [max_eq_right h]; nlinarith [mul_nonneg hp hH]
      · have hp : 0 ≤ 4 * d * H := by positivity
        rw [max_eq_left h]; nlinarith [mul_le_mul_of_nonneg_left hc0 hp]
    have h4 : 4 * d * (2 * d * G * R) + 1 ≤ e ^ (D + 3) := by
      have w360717 : (4 : ℝ) ^ (D + 1) ≤ e ^ (D + 1) := pow_le_pow_left₀ (by norm_num) w731842 _
      have w754179 : 10 * d ^ 2 * G ≤ e := by nlinarith
      have w469865 : (1 : ℝ) ≤ d ^ 2 := one_le_pow₀ hd
      have h1 : 1 ≤ 2 * d ^ 2 * G * 4 ^ (D + 1) * e := by
        have : 1 ≤ 2 * d ^ 2 * G := by nlinarith
        have : 1 ≤ 2 * d ^ 2 * G * 4 ^ (D + 1) := by nlinarith
        nlinarith
      calc 4 * d * (2 * d * G * R) + 1 = 8 * d ^ 2 * G * 4 ^ (D + 1) * e + 1 := by
            rw [w758988]; ring
        _ ≤ 10 * d ^ 2 * G * 4 ^ (D + 1) * e := by nlinarith
        _ ≤ e * e ^ (D + 1) * e := by gcongr
        _ = e ^ (D + 3) := by ring
    have w032940 : (2 : ℝ) ^ D ≤ e ^ D := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have w090448 : g ≤ e ^ 2 := by nlinarith
    calc (2 : ℝ) ^ D * ((4 * d * max H (2 * d * G * R) + 1) * g ^ (D + 1))
        ≤ e ^ D * ((e ^ (D + 3) * (1 + H)) * (e ^ 2) ^ (D + 1)) := by
          gcongr
          exact hmax.trans (by gcongr)
      _ = e ^ (4 * D + 5) * (1 + H) := by ring
      _ ≤ e ^ (10 * D) * (1 + H) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ he1 (by omega)) (by linarith)

omit [NumberField F] in
private lemma w345338 (a : 𝓞 F) (M : ℕ → 𝓞 F) (D : ℕ) (E A : ℝ) (hE : 1 ≤ E)
    (lam : InfinitePlace F → ℝ) (w605702 : ∀ w, lam w = A - Real.log (w (a : F)))
    (hpos : ∀ w : InfinitePlace F, 0 < w (a : F)) (w740422 : ∀ w, 0 ≤ lam w)
    (w128505 : ∀ w, lam w / 2 ^ D ≤ A) (cut : ℕ → ℕ) (w469651 : ∀ k, cut k = min k (2 ^ D - 1))
    (hMb : ∀ k (w : InfinitePlace F),
      E ^ (D + 1) * Real.exp (-(lam w * cut k / 2 ^ D)) ≤ w (M k : F) ∧
        w (M k : F) ≤ (4 * E) ^ (D + 1) * Real.exp (-(lam w * cut k / 2 ^ D))) :
    (∀ k (w : InfinitePlace F), w (M k : F) ≤ 4 ^ (D + 1) * Real.exp A * w (M (k + 1) : F)) ∧
      (∀ w : InfinitePlace F, 1 ≤ w (M 0 : F)) ∧
      ∀ w : InfinitePlace F, w (M (2 ^ D - 1) : F) ≤ (4 * E) ^ (D + 1) * w (a : F) := by
  have h2D : (0 : ℝ) < 2 ^ D := by positivity
  refine ⟨fun k w => ?_, fun w => ?_, fun w => ?_⟩
  · have hc : (cut (k + 1) : ℝ) ≤ cut k + 1 := by
      exact_mod_cast (show cut (k + 1) ≤ cut k + 1 by rw [w469651, w469651]; omega)
    have hl := w740422 w
    have h1 := (hMb k w).2
    have h2 := (hMb (k + 1) w).1
    have h3 : E ^ (D + 1) * Real.exp (-(lam w * (cut k + 1) / 2 ^ D)) ≤
        E ^ (D + 1) * Real.exp (-(lam w * cut (k + 1) / 2 ^ D)) := by
      gcongr
    have h4 : Real.exp (-(lam w * cut k / 2 ^ D)) =
        Real.exp (lam w / 2 ^ D) * Real.exp (-(lam w * (cut k + 1) / 2 ^ D)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h5 : Real.exp (lam w / 2 ^ D) ≤ Real.exp A := Real.exp_le_exp.mpr (w128505 w)
    calc w (M k : F) ≤ (4 * E) ^ (D + 1) * Real.exp (-(lam w * cut k / 2 ^ D)) := h1
      _ = 4 ^ (D + 1) * Real.exp (lam w / 2 ^ D) *
          (E ^ (D + 1) * Real.exp (-(lam w * (cut k + 1) / 2 ^ D))) := by rw [h4, mul_pow]; ring
      _ ≤ 4 ^ (D + 1) * Real.exp A * w (M (k + 1) : F) := by gcongr; linarith
  · have h1 := (hMb 0 w).1
    have hc0 : cut 0 = 0 := by rw [w469651]; simp
    rw [hc0] at h1
    simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at h1
    have h2 : 1 ≤ E ^ (D + 1) := one_le_pow₀ hE
    linarith
  · have hwa := hpos w
    have h2 := (hMb (2 ^ D - 1) w).2
    have hc : (cut (2 ^ D - 1) : ℝ) = 2 ^ D - 1 := by
      have h1 : cut (2 ^ D - 1) = 2 ^ D - 1 := by rw [w469651]; simp
      rw [h1, Nat.cast_sub Nat.one_le_two_pow]
      push_cast; ring
    rw [hc] at h2
    have h3 : Real.exp (-(lam w * (2 ^ D - 1) / 2 ^ D)) ≤ w (a : F) := by
      have h4 : -(lam w * (2 ^ D - 1) / 2 ^ D) = (Real.log (w (a : F)) - A) + lam w / 2 ^ D := by
        rw [w605702]; field_simp; ring
      rw [h4, Real.exp_add, Real.exp_sub, Real.exp_log hwa]
      have h5 : Real.exp (lam w / 2 ^ D) ≤ Real.exp A := Real.exp_le_exp.mpr (w128505 w)
      rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos A)]
      gcongr
    calc w (M (2 ^ D - 1) : F)
        ≤ (4 * E) ^ (D + 1) * Real.exp (-(lam w * (2 ^ D - 1) / 2 ^ D)) := h2
      _ ≤ (4 * E) ^ (D + 1) * w (a : F) := by gcongr

theorem w659708 : w319393 := by
  intro F _ _ b G a A hG hb ha hA hsize
  classical
  obtain ⟨w110546, w517617, w439291, w671926⟩ := w562369 G A hG hsize
  have w750152 : 2 ≤ v436608 F := by unfold v436608; omega
  have w811978 : (finrank ℚ F : ℝ) ≤ 2 ^ v436608 F := by
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (finrank ℚ F)
    have h2 : 2 ^ Nat.clog 2 (finrank ℚ F) ≤ 2 ^ v436608 F :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ 2)
    exact_mod_cast h1.trans h2
  obtain ⟨hpos, hsum⟩ := w000328 a ha A hA
  obtain ⟨lam, w605702⟩ : ∃ lam : InfinitePlace F → ℝ, lam = fun w => A - Real.log (w (a : F)) :=
    ⟨_, rfl⟩
  have w740422 : ∀ w, 0 ≤ lam w := fun w => by rw [w605702]; exact (hpos w).2
  have hsum' : ∑ w : InfinitePlace F, (w.mult : ℝ) * lam w ≤ finrank ℚ F * A := by
    rw [w605702]; exact hsum
  have h2D : (0 : ℝ) < 2 ^ v436608 F := by positivity
  have w128505 : ∀ w, lam w / 2 ^ v436608 F ≤ A := by
    intro w
    have hm : (1 : ℝ) ≤ w.mult := by exact_mod_cast w.one_le_mult
    have := Finset.single_le_sum (f := fun w : InfinitePlace F => (w.mult : ℝ) * lam w)
      (fun w _ => mul_nonneg (Nat.cast_nonneg _) (w740422 w)) (Finset.mem_univ w)
    rw [div_le_iff₀ h2D]
    nlinarith [w740422 w]
  obtain ⟨z, hz⟩ := v305056 a ha A hA
  have w430034 : ∀ i : Fin (v436608 F), ∃ u : 𝓞 F, ∀ w : InfinitePlace F,
      w640820 F * Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ v436608 F) ≤ w (u : F) ∧
      w (u : F) ≤ 3 * w640820 F * Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ v436608 F) := by
    intro i
    apply w911991
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) hsum'
    have hq : (2 : ℝ) ^ (i : ℕ) / 2 ^ v436608 F ≤ 1 := by
      rw [div_le_one h2D]
      exact pow_le_pow_right₀ (by norm_num) i.2.le
    have := w740422 w
    have hm : (0 : ℝ) ≤ w.mult := Nat.cast_nonneg _
    calc (w.mult : ℝ) * (lam w * 2 ^ (i : ℕ) / 2 ^ v436608 F)
        = (w.mult : ℝ) * lam w * (2 ^ (i : ℕ) / 2 ^ v436608 F) := by ring
      _ ≤ (w.mult : ℝ) * lam w * 1 := by gcongr
      _ = _ := by ring
  choose u hu using w430034
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = w640820 F * Real.exp A := ⟨_, rfl⟩
  have w400209 : 1 ≤ E := by rw [hE]; nlinarith [Real.add_one_le_exp A]
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = ⌈E⌉₊ := ⟨_, rfl⟩
  have hg1 : E ≤ g := hg ▸ Nat.le_ceil E
  have hg2 : (g : ℝ) ≤ E + 1 := hg ▸ (Nat.ceil_lt_add_one (by linarith)).le
  obtain ⟨t, ht⟩ : ∃ t : Fin (v436608 F + 1) → 𝓞 F, t = Fin.lastCases (a * z) u := ⟨_, rfl⟩
  obtain ⟨w996693, w829616⟩ : ∃ w996693 : ℕ → Fin (v436608 F + 1) → Bool,
      w996693 = fun k => Fin.lastCases true (fun i => k.testBit i) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Fin (v436608 F + 1) → 𝓞 F,
      f = fun k j => if w996693 k j then t j else (g : 𝓞 F) := ⟨_, rfl⟩
  obtain ⟨cut, w469651⟩ : ∃ cut : ℕ → ℕ, cut = fun k => min k (2 ^ v436608 F - 1) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ → 𝓞 F, M = fun k => ∏ j, f (cut k) j := ⟨_, rfl⟩
  obtain ⟨w482496, hxw⟩ : ∃ w482496 : InfinitePlace F → ℕ → Fin (v436608 F + 1) → ℝ, w482496 = fun w k =>
      Fin.lastCases 0
        (fun i => if k.testBit i then lam w * 2 ^ (i : ℕ) / 2 ^ v436608 F else 0) := ⟨_, rfl⟩
  have hfac : ∀ k w j, E * Real.exp (-w482496 w k j) ≤ w (f k j : F) ∧
      w (f k j : F) ≤ 4 * E * Real.exp (-w482496 w k j) := by
    intro k w j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [hf, w829616, hxw, ht, Fin.lastCases_last, ite_true, neg_zero, Real.exp_zero, mul_one]
      obtain ⟨h1, h2⟩ := hz w
      rw [hE]
      constructor <;> nlinarith [Real.exp_pos A]
    · by_cases hb' : k.testBit i
      · simp only [hf, w829616, hxw, ht, Fin.lastCases_castSucc, hb', ite_true]
        obtain ⟨h1, h2⟩ := hu i w
        have hx : Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ v436608 F) =
            Real.exp A * Real.exp (-(lam w * 2 ^ (i : ℕ) / 2 ^ v436608 F)) := by
          rw [← Real.exp_add]; ring_nf
        rw [hx] at h1 h2
        have := Real.exp_pos (-(lam w * 2 ^ (i : ℕ) / 2 ^ v436608 F))
        rw [hE]
        constructor <;> nlinarith [Real.exp_pos A]
      · simp only [hf, w829616, hxw, ht, Fin.lastCases_castSucc, hb', Bool.false_eq_true, ite_false,
          neg_zero, Real.exp_zero, mul_one]
        have hw : w (((g : 𝓞 F)) : F) = g := by
          rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]; simp
        rw [hw]
        constructor <;> linarith
  have w691744 : ∀ w k, k < 2 ^ v436608 F → ∑ j, w482496 w k j = lam w * k / 2 ^ v436608 F := by
    intro w k hk
    rw [Fin.sum_univ_castSucc]
    simp only [hxw, Fin.lastCases_last, Fin.lastCases_castSucc, add_zero]
    have h' := congrArg (Nat.cast (R := ℝ)) (w372525 (v436608 F) k hk)
    push_cast at h'
    rw [← h', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have w283173 : ∀ k, cut k < 2 ^ v436608 F := by
    intro k; rw [w469651]; have : 0 < 2 ^ v436608 F := by positivity
    simp only; omega
  have hMb : ∀ k (w : InfinitePlace F),
      E ^ (v436608 F + 1) * Real.exp (-(lam w * cut k / 2 ^ v436608 F)) ≤ w (M k : F) ∧
      w (M k : F) ≤ (4 * E) ^ (v436608 F + 1) * Real.exp (-(lam w * cut k / 2 ^ v436608 F)) := by
    intro k w
    have := w267939 (f (cut k)) w E (w482496 w (cut k)) (by linarith) (hfac (cut k) w)
    rw [w691744 w _ (w283173 k)] at this
    rw [hM]
    exact this
  have w646646 : ∀ k, M k ≠ 0 := by
    intro k hk
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have h1 := (hMb k w).1
    rw [hk] at h1
    have : 0 < E ^ (v436608 F + 1) * Real.exp (-(lam w * cut k / 2 ^ v436608 F)) := by positivity
    simp at h1
    linarith
  obtain ⟨w502249, w623877, hlast⟩ := w345338 a M (v436608 F) E A w400209 lam
    (fun w => by rw [w605702]) (fun w => (hpos w).1) w740422 w128505 cut (fun k => by rw [w469651]) hMb
  have w149315 : ∀ k, a ∣ M k := by
    intro k
    have h : f (cut k) (Fin.last (v436608 F)) = a * z := by simp [hf, w829616, ht]
    rw [hM]
    exact (dvd_mul_right a z).trans (h ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
  have w000496 : ∀ k, k < 2 ^ v436608 F →
      M k = (∏ j ∈ Finset.univ.filter (fun j => w996693 k j = true), t j) *
        (g : 𝓞 F) ^ (Finset.univ.filter (fun j => ¬ w996693 k j = true)).card := by
    intro k hk
    have w960916 : cut k = k := by rw [w469651]; simp only; omega
    rw [hM]
    simp only [w960916, hf]
    rw [Finset.prod_ite, Finset.prod_const]
  have w256002 : 1 ≤ g := by exact_mod_cast w400209.trans hg1
  have hlast' : ∀ w : InfinitePlace F, 2 * finrank ℚ F * G * w (M (2 ^ v436608 F - 1) : F) ≤
      2 * finrank ℚ F * G * (4 * E) ^ (v436608 F + 1) * w (a : F) := by
    intro w
    have : (0 : ℝ) ≤ 2 * finrank ℚ F * G := by positivity
    calc 2 * finrank ℚ F * G * w (M (2 ^ v436608 F - 1) : F)
        ≤ 2 * finrank ℚ F * G * ((4 * E) ^ (v436608 F + 1) * w (a : F)) := by
          gcongr; exact hlast w
      _ = _ := by ring
  have w004267 : Real.exp (10 * v436608 F * A) = Real.exp A ^ (10 * v436608 F) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have w277240 : 3 * w640820 F ≤ Real.exp A := by nlinarith
  refine ⟨t, fun i => ?_, fun x => ?_⟩
  · apply w220405
    intro w
    have h3 : Real.exp (3 * A) = Real.exp A ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have he1 : 1 ≤ Real.exp A := Real.one_le_exp_iff.mpr w671926
    have hee : Real.exp A * Real.exp A ≤ Real.exp A ^ 3 := by nlinarith
    rw [h3]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [ht, Fin.lastCases_last]
      have h1 := (hz w).2
      have : 3 * w640820 F * Real.exp A ≤ Real.exp A * Real.exp A := by
        gcongr
      linarith
    · simp only [ht, Fin.lastCases_castSucc]
      have h1 := (hu i w).2
      have hx : Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ v436608 F) ≤ Real.exp A := by
        apply Real.exp_le_exp.mpr
        have := w740422 w
        have : 0 ≤ lam w * 2 ^ (i : ℕ) / 2 ^ v436608 F := by positivity
        linarith
      have : 3 * w640820 F * Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ v436608 F) ≤
          Real.exp A * Real.exp A := by
        gcongr
      linarith
  obtain ⟨c, x₁, heq, hx₁, hc⟩ := w179955 hG hb a ha (v436608 F) g w256002 t w996693 M w646646 w149315
    w000496 _ _ w502249 w623877 hlast' x
  obtain ⟨w179759, w671499⟩ := w735426 (finrank ℚ F) G (w640820 F) (Real.exp A)
    (house ((a * x : 𝓞 F) : F)) g (v436608 F) w110546 hG w517617 w439291 w750152 (by rw [← hE]; linarith)
    (by exact_mod_cast w256002) (house_nonneg _)
  refine ⟨c, x₁, heq, hx₁.trans ?_, fun i J => (hc i J).trans ?_⟩
  · rw [w004267, hE]; exact w179759
  · rw [w004267]; exact w671499

end w439130.w906888
