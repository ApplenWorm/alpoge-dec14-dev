module
public import P.M71067

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial NumberField Height Module w121505 w950109

private lemma w175166 {𝒞 : Cone} {L L' : Type} [Field L] [Field L']
    [Algebra L L'] {D : w950109 𝒞 L L'} {C C' : ℝ}
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hC : C ≤ C') (hD : D.w439252 C t y) :
    D.w439252 C' t y := by
  have h₁ : Real.exp C ≤ Real.exp C' := Real.exp_le_exp.mpr hC
  have h₂ : Real.exp (-C') ≤ Real.exp (-C) := Real.exp_le_exp.mpr (neg_le_neg hC)
  obtain ⟨b₁, b₂, b₃, b₄, w758661, b₆, w993495⟩ := hD
  refine ⟨fun φ => (b₁ φ).trans h₁, fun φ ψ h => h₂.trans (b₂ φ ψ h), fun φ => (b₃ φ).trans h₁,
    fun φ ψ h => h₂.trans (b₄ φ ψ h), fun φ => ?_, fun φ => ?_, fun φ f => (w993495 φ f).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, w264725⟩ := w758661 φ
    exact ⟨⟨i, h₂.trans hi⟩, fun v => (w264725 v).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, w264725⟩ := b₆ φ
    exact ⟨⟨i, h₂.trans hi⟩, fun f => (w264725 f).trans h₁⟩

private lemma w758785 {x c c' j : ℝ} (hj : 0 ≤ j) (hc : c ≤ c') (h : x ≤ c * j) :
    x ≤ c' * j :=
  h.trans (mul_le_mul_of_nonneg_right hc hj)

private lemma w233950 {n : ℤ} (hn : 0 < n) : w439130.v023688 n = Real.log n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold w439130.v023688
  rw [abs_of_pos (by linarith), max_eq_right hn₁]

private lemma w569752 {x n : ℤ} {c : ℝ} (hn : 0 < n) (hx : |(x : ℝ)| ≤ n * Real.exp c) :
    w439130.v023688 x ≤ Real.log n + max c 0 := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : Real.exp c ≤ Real.exp (max c 0) := Real.exp_le_exp.mpr (le_max_left _ _)
  have he₁ : 1 ≤ Real.exp (max c 0) := Real.one_le_exp (le_max_right _ _)
  unfold w439130.v023688
  rw [← Real.log_exp (max c 0), ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  apply max_le
  · nlinarith
  · exact hx.trans (mul_le_mul_of_nonneg_left he (by linarith))

private lemma w157142 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    0 < w642414 S A :=
  Finset.prod_pos fun q hq => pow_pos (hS q hq).pos _

private lemma w606375 {𝒞 : Cone} {d₀ d' : ℕ} {X : ℚ} {S : Finset ℕ}
    {ζ : w121505 𝒞 d₀ d' → ℤ} (h : w209210 d₀ d' X S ζ) : ζ (v485645 0) = X.num := by
  obtain ⟨h₁, hc, hX, -⟩ := h
  rw [← hX]
  exact (Rat.num_div_eq_of_coprime h₁ (Int.isCoprime_iff_gcd_eq_one.mp hc)).symm

private def w169093 {𝒞 : Cone} {d₀ d' : ℕ} (w821149 w724875 w891929 : w121505 𝒞 d₀ d' → ℤ)
    (w890194 : Fin 6 → ℤ) : w121505 𝒞 d₀ d' → ℤ
  | Sum.inl (true, l) => w821149 (Sum.inl (true, l))
  | Sum.inl (false, l) => w724875 (Sum.inl (false, l))
  | Sum.inr (Sum.inl l) => w891929 (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inr i) => w890194 i

theorem w021912 : w357160 := by
  intro w095606 w792862 w074880 w572634 w194334 w790002 w364377 w609883 w988592 w094850 w538368 𝒞 g e d ε hg hε
  refine ⟨⌈2 / ε⌉₊ + 1, fun a ha d₀ d' a' a₀ α => ?_⟩
  obtain ⟨w151962, w436837⟩ := w095606 𝒞
  obtain ⟨C₁, hC₁⟩ := w792862 𝒞 g d (max (max (𝒞.k₁ : ℝ) w151962) 0) a₀ α
  obtain ⟨C₂, hC₂⟩ := w074880 𝒞 g d (max (max (𝒞.k₁ : ℝ) w151962) 0) C₁ a₀ α
  obtain ⟨C₃, w512983⟩ := w572634 𝒞 g d (max (max (𝒞.k₁ : ℝ) w151962) 0) (max C₁ C₂) a₀ α
  obtain ⟨c₀, C₄, -, w538917⟩ := w194334 𝒞 g d (max (max (𝒞.k₁ : ℝ) w151962) 0) (max (max C₁ C₂) C₃) a₀ α
  obtain ⟨C₅, w400955⟩ := w790002 𝒞 g d (max (max (𝒞.k₁ : ℝ) w151962) 0) C₄ c₀ a₀ α
  obtain ⟨C₆, w664067⟩ := w364377 𝒞 g d (max (max (𝒞.k₁ : ℝ) w151962) 0) (max C₁ C₄) a₀ α
  obtain ⟨C₇, w887118⟩ :=
    w988592 𝒞 g e d (max (max (𝒞.k₁ : ℝ) w151962) 0) (max (max C₁ C₄) (max C₂ C₅)) a₀ α
  obtain ⟨C₈, w157252⟩ := w094850 𝒞 g e d (max (max (𝒞.k₁ : ℝ) w151962) 0) C₁ c₀ a₀ α
  have hsum : (0 : ℝ) ≤ a + a' + 1 := by positivity
  obtain ⟨C, hC₀, w791161, w920800, w065567, w338861, w644552⟩ : ∃ C : ℝ, 0 ≤ C ∧ 2 * |C₂| ≤ C ∧ C₅ ≤ C ∧
      C₆ ≤ C ∧ 2 * |C₇| * (a + a' + 1) + 1 ≤ C ∧ |C₈| * (a + a' + 1) ≤ C := by
    have h₇ : 0 ≤ 2 * |C₇| * (a + a' + 1) + 1 := by positivity
    have h₈ : 0 ≤ |C₈| * (a + a' + 1) := by positivity
    refine ⟨2 * |C₂| + |C₅| + |C₆| + (2 * |C₇| * (a + a' + 1) + 1) + |C₈| * (a + a' + 1),
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith [abs_nonneg C₂, abs_nonneg C₅, abs_nonneg C₆, le_abs_self C₅, le_abs_self C₆]
  refine ⟨C, ?_⟩
  intro L L' _ _ _ _ _ hL hL' hd t y hadj hrel hΔ ht w677666
  subst hL hL'
  set K : ℝ := max (max (𝒞.k₁ : ℝ) w151962) 0 with hK
  have hN : w256841 t = logHeight t / (finrank ℚ L : ℝ) := rfl
  rw [← hN] at w677666
  have w513829 : 0 ≤ w256841 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hJ₁ : 0 ≤ w256841 t + 1 := by linarith
  have hg₀ : (0 : ℝ) < g := by exact_mod_cast hg
  have hδ : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
    have h₁ : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    have h₂ : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
    rw [← h₂]
    exact_mod_cast h₁
  have w771924 : 0 ≤ ((e : ℝ) + ε) * w256841 t := mul_nonneg (by positivity) w513829
  have w162930 : 0 ≤ (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) := mul_nonneg hg₀.le hδ
  have hW : ∃ f, aeval (𝒞.w071940 t y) (𝒞.W f) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h₀ : (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) = 0 := funext hcon
    rw [h₀, logHeight_zero, zero_div, mul_zero] at w677666
    linarith
  have w790760 : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ K * (w256841 t + 1) := by
    have w703229 := w436837 L L' t y hrel
    rw [mul_div_assoc, ← hN] at w703229
    have h₁ := mul_le_mul_of_nonneg_left w703229 hg₀.le
    have h₂ : (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) <
        g * (𝒞.k₁ * w256841 t + w151962) := by linarith
    have h₃ := lt_of_mul_lt_mul_left h₂ hg₀.le
    have hk : (𝒞.k₁ : ℝ) ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
    have hch : w151962 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith [mul_le_mul_of_nonneg_right hk w513829]
  have w926297 : 𝒞.w846342 d K a₀ α t y := ⟨hd, hadj, hrel, hΔ, ht, hW, w790760⟩
  obtain ⟨D, w675665, w826361, w731726, w027689, w049386, w214590, w101860⟩ := hC₁ L L' t y w926297
  obtain ⟨w821149, w518035, w628236, w055842⟩ := hC₂ L L' t y D w926297 w675665 w826361 w731726 w027689 w049386 w214590 w101860
  have hn : 0 < w821149 (den true) := w518035.1
  have m₁₂ : C₁ ≤ max C₁ C₂ := le_max_left _ _
  obtain ⟨S, hSp, w935674, w961691⟩ := w512983 L L' t y D (w821149 (den true)) w926297 w675665
    (w175166 m₁₂ w826361) (w758785 hJ₁ m₁₂ w731726)
    (w758785 hJ₁ m₁₂ w027689) (fun v => w758785 hJ₁ m₁₂ (w049386 v))
    (w758785 hJ₁ m₁₂ w214590) hn (w758785 hJ₁ (le_max_right _ _) w628236)
  have w725719 : C₁ ≤ max (max C₁ C₂) C₃ := le_trans m₁₂ (le_max_left _ _)
  obtain ⟨w557457, w970961, w379263, hS₁, hS₂, w716014, w501735, w439471, w713574⟩ := w538917 L L' t y D (w821149 (den true)) S w926297
    w675665 (w175166 w725719 w826361) (fun v => w758785 hJ₁ w725719 (w049386 v)) hSp w935674
    (w758785 hJ₁ (le_max_right _ _) w961691)
  obtain ⟨w724875, w718756, w245289, w737034, w568478⟩ := w400955 L L' t y w557457 S hSp w926297 w970961 w379263 hS₁ hS₂ w501735 w439471 w713574
  have hnS : 0 < w724875 (den false) := w718756.1
  obtain ⟨w891929, w141934, w057141⟩ := w664067 L L' t y D w557457 w926297 w675665 w970961
    (w758785 hJ₁ (le_max_left _ _) w731726) (w758785 hJ₁ (le_max_right _ _) hS₁)
    (w758785 hJ₁ (le_max_left _ _) w027689) (w758785 hJ₁ (le_max_right _ _) w716014)
  have m₁ : C₁ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_left _ _) (le_max_left _ _)
  have m₄ : C₄ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_right _ _) (le_max_left _ _)
  have m₂ : C₂ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_left _ _) (le_max_right _ _)
  have w825593 : C₅ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨w640087, w393951⟩ := w887118 a a' L L' t y D w557457 (w821149 (den true)) (w724875 (den false)) w926297 w675665 w970961
    (w758785 hJ₁ m₁ w027689) (w758785 hJ₁ m₄ hS₂)
    (w758785 hJ₁ m₁ w214590) (w758785 hJ₁ m₄ w439471)
    (w758785 hJ₁ m₄ w716014) hn hnS (w758785 hJ₁ m₂ w628236)
    (w758785 hJ₁ w825593 w737034)
  obtain ⟨w890194, w637320⟩ := w609883 𝒞 (finrank ℚ L) (finrank ℚ L')
    (w467481 D w557457 (w821149 (den true)) (w724875 (den false)) g e a a') S w640087 hSp
  let ζ : w121505 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ := w169093 w821149 w724875 w891929 w890194
  obtain ⟨w883164, w634597⟩ := w637320 ζ fun _ => rfl
  have w742597 : D.w012522 _ _ true t y ζ := w518035
  have w489717 : w557457.w012522 _ _ false t y ζ := w718756
  have w597332 : w112390 _ _ D w557457 ζ := w141934
  have w557766 : w209210 _ _ (w467481 D w557457 (ζ (den true)) (ζ (den false)) g e a a') S ζ :=
    w883164
  obtain ⟨w317217, hunit⟩ := w538368 𝒞 g e d a a' K a₀ α L L' t y D w557457 S ζ w926297 w675665 w970961 w742597 w489717 w597332 w557766
  have hu : ζ (v485645 2) = (w642414 S (w467481 D w557457 (w821149 (den true)) (w724875 (den false))
      g e a a').num : ℤ) := by
    rw [w883164.2.2.2.1, w606375 w883164]
  have ha₁ : 2 ≤ (a : ℝ) * ε := by
    have h₁ : 2 / ε ≤ (a : ℝ) := by
      have := Nat.le_ceil (2 / ε)
      have h₂ : ((⌈2 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ a := by exact_mod_cast ha
      push_cast at h₂
      linarith
    exact (div_le_iff₀ hε).mp h₁
  have ha₀ : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at ha₁; linarith
    · exact h
  have w169087 := w157252 a a' ha₀ L L' t y D w557457 (w821149 (den true)) (w724875 (den false)) S w926297 w675665 w826361 hSp w935674
    hn w970961 w379263 hnS w245289
  have w080108 : w439130.v023688 (w821149 (den true)) = Real.log (w821149 (den true)) := w233950 hn
  have hd₁ : (1 : ℝ) ≤ finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have ha₂ : (1 : ℝ) ≤ a := by exact_mod_cast ha₀
  have w796086 : max C₂ 0 ≤ |C₂| := max_le (le_abs_self _) (abs_nonneg _)
  refine ⟨ζ, w317217, hunit, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact_mod_cast w157142 hSp _
  · intro l
    change w439130.v023688 (ζ l) ≤ C * (w256841 t + 1)
    rcases l with ⟨c, l⟩ | l | i
    · cases c
      · exact w758785 hJ₁ w920800 (w568478 _ rfl)
      · have h₁ := w569752 hn (w055842 (Sum.inl (true, l)) rfl)
        have h₂ := mul_le_mul_of_nonneg_right (le_abs_self C₂) hJ₁
        have h₃ := mul_le_mul_of_nonneg_right w791161 hJ₁
        change w439130.v023688 (w821149 _) ≤ C * (w256841 t + 1)
        linarith [mul_nonneg (abs_nonneg C₂) w513829]
    · exact w758785 hJ₁ w065567 (w057141 l)
    · have h₁ := w634597 i
      have h₂ := mul_le_mul_of_nonneg_right (le_abs_self C₇)
        (mul_nonneg hsum hJ₁)
      have h₃ := mul_le_mul_of_nonneg_right w338861 hJ₁
      change w439130.v023688 (w890194 i) ≤ C * (w256841 t + 1)
      linarith
  · intro l hl
    rcases l with ⟨c, l⟩ | l
    · cases c
      · exact absurd hl (by simp [v232321])
      · have h₁ := w569752 hn (w055842 (Sum.inl (true, l)) rfl)
        change w439130.v023688 (w821149 _) ≤ w439130.v023688 (w821149 (den true)) + C
        rw [w080108]
        linarith [abs_nonneg C₂]
    · exact absurd hl (by simp [v232321])
  · change (a' : ℝ) * w439130.v023688 (w821149 (den true)) + ε * a * (logHeight t / finrank ℚ L) / 2 ≤
      Real.log ((ζ (v485645 2) : ℤ) : ℝ)
    rw [hu, w080108, ← hN, Int.cast_natCast]
    set Q := (g : ℝ) * (logHeight (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) / finrank ℚ L') -
      e * w256841 t - g * (Real.log |(discr L : ℝ)| / finrank ℚ L) with hQ
    have hQ₁ : ε * w256841 t + C < Q := by rw [hQ]; linarith
    have w437290 : (1 : ℝ) ≤ a * finrank ℚ L' := one_le_mul_of_one_le_of_one_le ha₂ hd₁
    have h₁ := mul_le_mul_of_nonneg_left hQ₁.le (by positivity : (0 : ℝ) ≤ a * finrank ℚ L')
    have h₂ : (a : ℝ) * ε / 2 ≤ finrank ℚ L' * ((a : ℝ) * ε - 1) := by
      have h := mul_le_mul_of_nonneg_right hd₁ (by linarith : (0 : ℝ) ≤ a * ε - 1)
      linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ w513829
    have h₄ := mul_le_mul_of_nonneg_right w437290 hC₀
    have h₅ := mul_le_mul_of_nonneg_right (le_abs_self C₈) hsum
    linarith

end w439130.w611278
