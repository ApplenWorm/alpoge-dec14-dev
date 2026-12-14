import P.M55195
import P.M50014
import P.M93010

noncomputable section
namespace w439130.w906888.w487073
open NumberField Module Height w439130.V v896959
open w351061 (ht)
open w439130.w966260.Core (v827334)
open w439130.V.v756704 (v943885 w020071 w380005 w136923
  w569517)

private theorem w083531 (F : Type) [Field F] [NumberField F] : 0 ≤ w697787 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ w836812 F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold w697787
  positivity

private theorem w310652 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (x : 𝓞 F) :
    w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem w360409 : w458346 := by
  intro w991390 w527068 w422377 w326121 w335322 γ Φ B _ _ s 𝓜 l D c W A hA F _ _ v a b w573381
  classical
  have : Nonempty Φ := ⟨𝓜.w353116 𝓜.root⟩
  have w961853 : ∀ g, v g ≠ 0 := fun g h => by simpa [h] using w573381 g
  choose fa w741467 using fun w : InfinitePlace F => Finite.exists_max fun g => w (v g)
  choose fb hfb using fun w : FinitePlace F => Finite.exists_max fun g => w (v g)
  have w084262 : ∀ w : InfinitePlace F, 1 ≤ w (v (fa w)) := fun w =>
    w380005 w.1 𝓜.inv v w573381 (w741467 w)
  have w902986 : ∀ w : FinitePlace F, 1 ≤ w (v (fb w)) := fun w =>
    w380005 w.1 𝓜.inv v w573381 (hfb w)
  obtain ⟨hsupp, hsum⟩ := w991390 F Φ v fa fb
  obtain ⟨n, hn⟩ : ∃ n : FinitePlace F → ℝ, n = fun w => Real.posLog (w (v (fb w))) := ⟨_, rfl⟩
  have w972619 : (Function.support n).Finite := by subst hn; exact hsupp
  have hsum' : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) + ∑ᶠ w, n w ≤
      ∑ f, logHeight₁ (v f) := by subst hn; exact hsum
  have w998374 : ∀ w, n w = Real.log (w (v (fb w))) := fun w => by
    subst hn; exact w020071 (w902986 w)
  have w143865 : ∀ w, 0 ≤ n w := fun w => by subst hn; exact Real.posLog_nonneg
  set w573637 := ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) with w916062
  have w855383 : 0 ≤ w573637 := Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have w494229 : 0 ≤ ∑ᶠ w, n w := finsum_nonneg w143865
  set H := ∑ f, logHeight₁ (v f) with hH
  have w274705 : ∑ᶠ w, n w ≤ H := by linarith
  have w152520 : 0 ≤ H := by linarith
  have w121210 : ∀ w : FinitePlace F, n w = 0 → ∀ g, w (v g) = 1 := by
    intro w h0 g
    have h1 : w (v (fb w)) ≤ 1 := not_lt.mp fun h => by
      have := Real.log_pos h
      rw [← w998374 w, h0] at this
      exact lt_irrefl _ this
    exact w136923 w.1 𝓜.inv v w573381 (hfb w) h1 g
  have w968864 : ∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w := fun w => by
    subst hn; exact w569517 w527068 w (w961853 _)
  obtain ⟨m, S, hm0, w092287, hS, hnS, w956764⟩ := w326121 F n A hA w972619 w968864
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have w671926 : (0 : ℝ) < A := by linarith
  have w190203 : ∀ w : InfinitePlace F, 0 ≤ Real.posLog (w (v (fa w))) / A := fun w =>
    div_nonneg Real.posLog_nonneg w671926.le
  obtain ⟨t, w175679, w082701⟩ := w335322 F (fun w => Real.posLog (w (v (fa w))) / A) w190203
  have w846707 : t ≠ 0 := by
    rintro rfl
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have h := (w082701 w).1
    simp only [map_zero, Real.log_zero, neg_zero] at h
    linarith [w190203 w]
  have w960645 : (m : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hm0
  let u : Bool → Fˣ := fun j => cond j (Units.mk0 t w846707) (Units.mk0 (m : F) w960645)
  have w110546 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w935610 : ∑ f, ht (v f) = H / finrank ℚ F := by rw [hH, Finset.sum_div]; rfl
  have hfE := w083531 F
  have w830699 : 0 ≤ H / finrank ℚ F := by positivity
  have w774704 : ∀ j, ht (u j : F) ≤ 3 * ∑ f, ht (v f) + 4 * w697787 F := by
    rw [w935610]
    intro j
    cases j
    · change ht ((m : 𝓞 F) : F) ≤ _
      have h1 := w439130.V.v801307.w726462 m
      have h2 : 3 * (∑ᶠ w, n w) / finrank ℚ F ≤ 3 * (H / finrank ℚ F) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right w274705 (by positivity)) (by norm_num)
      linarith
    · change ht t ≤ _
      have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.posLog (w (v (fa w))) / A) = w573637 / A := by
        rw [w916062, Finset.sum_div]
        exact Finset.sum_congr rfl fun w _ => by ring
      have h2 : w573637 / A ≤ H := (div_le_self w855383 hA1).trans (by linarith)
      have h3 : w573637 / A / finrank ℚ F ≤ H / finrank ℚ F := div_le_div_of_nonneg_right h2 (by positivity)
      rw [h1] at w175679
      linarith
  have hinf : ∀ w : InfinitePlace F, ∃ κ : v943885 Φ B s, κ.v732368 l c W A ∧
      (∀ i, w (κ.w719260 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.w464261 𝓜 l D v u)) ≤
        l * Real.log (w (v (𝓜.w353116 (a w)))) + (D + c + s) * Real.posLog (w (v (fa w))) +
          W * (Real.posLog (w (v (fa w))) / A + 3) := by
    intro w
    obtain ⟨hlo, hhi⟩ := w082701 w
    have w217079 : 0 < w t := w.1.pos w846707
    have hlt : w ((u true : Fˣ) : F) < 1 := by
      change w t < 1
      exact (Real.log_neg_iff w217079).1 (by linarith [w190203 w])
    have hp : Real.posLog (w (v (fa w))) = Real.log (w (v (fa w))) := w020071 (w084262 w)
    have hA' : Real.log (w.1 (v (fa w))) ≤ A * -Real.log (w.1 ((u true : Fˣ) : F)) := by
      change Real.log (w (v (fa w))) ≤ A * -Real.log (w t)
      rw [← hp]
      calc Real.posLog (w (v (fa w))) = A * (Real.posLog (w (v (fa w))) / A) := (mul_div_cancel₀ _ w671926.ne').symm
        _ ≤ A * -Real.log (w t) := mul_le_mul_of_nonneg_left (by linarith) w671926.le
    obtain ⟨κ, hadm, w102971, hg⟩ :=
      (w422377 γ Φ B s 𝓜 l D c W A F w.1 v u (a w) (fa w) true w573381 (w741467 w) hlt.le).1 hlt hA'
    refine ⟨κ, hadm, w102971, ?_⟩
    have hg' : Real.log (w (κ.w464261 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.w353116 (a w)))) +
        D * Real.log (w (v (fa w))) + W * -Real.log (w t) := hg
    rw [← hp] at hg'
    have h1 := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (Real.posLog_nonneg (x := w (v (fa w))))
    have h2 := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg W : (0 : ℝ) ≤ W)
    linarith
  obtain ⟨w014643, htS⟩ : ∃ w014643 : FinitePlace F → ℝ, ∀ w, w014643 w = if w ∈ S then -Real.log (w (m : F)) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hfin : ∀ w : FinitePlace F, ∃ κ : v943885 Φ B s, κ.v732368 l c W A ∧
      (∀ i, w (κ.w719260 𝓜 v u i) ≤ 1) ∧
      (∀ r : ℝ, 0 ≤ r →
        ((∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) → r = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) →
        l * (Real.log (w ((v (𝓜.w353116 (b w)))⁻¹)) - r) - (D + c + s) * n w - W * w014643 w ≤
          -Real.log (w (κ.w464261 𝓜 l D v u))) ∧
      (w ∉ S → n w = 0 → Real.log (w (κ.w464261 𝓜 l D v u)) = 0) := by
    intro w
    obtain ⟨hN2, w107972⟩ := w527068 F w
    have hN1 : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (by omega : 1 < Ideal.absNorm w.maximalIdeal.asIdeal)
    have hm1 : w ((u false : Fˣ) : F) ≤ 1 := w310652 w m
    have w821316 : Real.log (w ((v (𝓜.w353116 (b w)))⁻¹)) = -Real.log (w (v (𝓜.w353116 (b w)))) := by
      rw [map_inv₀, Real.log_inv]
    have hcs := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (w143865 w)
    by_cases w945463 : w ∈ S
    · obtain ⟨hlt, hnA⟩ := hS w w945463
      have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
        change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
        rw [← w998374 w]; exact hnA
      obtain ⟨κ, hadm, w102971, hg⟩ :=
        (w422377 γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false w573381 (hfb w) hm1).1 hlt hA'
      refine ⟨κ, hadm, w102971, fun r hr0 _ => ?_, fun h _ => absurd w945463 h⟩
      have hg' : Real.log (w (κ.w464261 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.w353116 (b w)))) +
          D * Real.log (w (v (fb w))) + W * -Real.log (w (m : F)) := hg
      rw [← w998374 w] at hg'
      rw [htS w, if_pos w945463, w821316]
      have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
      linarith
    · by_cases hunit : ∀ i, w (v (𝓜.fr (b w) i)) = 1
      · obtain ⟨κ, hadm, w102971, hg⟩ :=
          (w422377 γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false w573381 (hfb w) hm1).2.1 hunit
        have hg' : Real.log (w (κ.w464261 𝓜 l D v u)) = l * Real.log (w (v (𝓜.w353116 (b w)))) +
            D * Real.log (w (v (fb w))) := hg
        refine ⟨κ, hadm, w102971, fun r hr0 _ => ?_, fun _ h0 => ?_⟩
        · rw [← w998374 w] at hg'
          rw [htS w, if_neg w945463, w821316]
          have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
          linarith
        · have hu := w121210 w h0
          simp [hg', hu]
      · push Not at hunit
        have hn' : n w ≠ 0 := fun h0 => by
          obtain ⟨i, hi⟩ := hunit
          exact hi (w121210 w h0 _)
        obtain ⟨hu, hnA⟩ := (hnS w w945463).resolve_left hn'
        have hlt : w ((u false : Fˣ) : F) < 1 := by
          change w (m : F) < 1
          rw [hu]; exact inv_lt_one_of_one_lt₀ hN1
        have w225177 : -Real.log (w (m : F)) = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
          rw [hu, Real.log_inv, neg_neg]
        have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
          change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
          rw [← w998374 w, w225177]; exact hnA
        have w462571 : ∀ i, ∃ e : ℤ, w.1 (v (𝓜.fr (b w) i)) = w.1 ((u false : Fˣ) : F) ^ e := fun i => by
          obtain ⟨e, he⟩ := w107972 _ (w961853 (𝓜.fr (b w) i))
          exact ⟨e, by change w (v (𝓜.fr (b w) i)) = w (m : F) ^ e; rw [he, hu, inv_zpow']⟩
        obtain ⟨κ, hadm, w102971, hg⟩ :=
          (w422377 γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false w573381 (hfb w) hm1).2.2 hlt hA' w462571
        refine ⟨κ, hadm, w102971, fun r _ hr => ?_, fun _ h0 => absurd h0 hn'⟩
        have hg' : Real.log (w (κ.w464261 𝓜 l D v u)) ≤ l * (Real.log (w (v (𝓜.w353116 (b w)))) +
            -Real.log (w (m : F))) + (D + c + s) * Real.log (w (v (fb w))) := hg
        rw [← w998374 w, w225177] at hg'
        rw [htS w, if_neg w945463, w821316, hr hunit]
        linarith
  choose a' ha' using hinf
  choose b' hb' using hfin
  refine ⟨u, a', b', w774704, fun w => ⟨(ha' w).1, (ha' w).2.1⟩, fun w => ⟨(hb' w).1, (hb' w).2.1⟩, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (FinitePlace F), T = w972619.toFinset ∪ S := ⟨_, rfl⟩
  have hoff : ∀ w, w ∉ T → w ∉ S ∧ n w = 0 := by
    intro w hw
    rw [hT, Finset.mem_union, Set.Finite.mem_toFinset, Function.mem_support, not_or, not_not] at hw
    exact ⟨hw.2, hw.1⟩
  have hST : S ⊆ T := hT ▸ Finset.subset_union_right
  have key : ∀ f : FinitePlace F → ℝ, (∀ w, w ∉ T → f w = 0) → ∑ᶠ w, f w = ∑ w ∈ T, f w :=
    fun f hf => finsum_eq_sum_of_support_subset f fun w hw => by
      by_contra h
      exact hw (hf w h)
  unfold w449595 w136331
  rw [key _ (fun w hw => ?_), key _ (fun w hw => ?_)]
  all_goals try (obtain ⟨h1, h0⟩ := hoff w hw; beta_reduce; first
    | exact (hb' w).2.2.2 h1 h0
    | (have hu := w121210 w h0
       rw [if_neg (fun ⟨i, hi⟩ => hi (hu _)), map_inv₀, hu, inv_one, Real.log_one, sub_zero]))
  have hd : (finrank ℚ F : ℝ) = ∑ x : InfinitePlace F, (x.mult : ℝ) := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have w167635 : ∀ x : InfinitePlace F, (x.mult : ℝ) * Real.log (x ((a' x).w464261 𝓜 l D v u)) ≤
      -(l * ((x.mult : ℝ) * Real.log (x ((v (𝓜.w353116 (a x)))⁻¹)))) +
        (D + c + s) * ((x.mult : ℝ) * Real.posLog (x (v (fa x)))) +
        W * ((x.mult : ℝ) * Real.posLog (x (v (fa x))) / A + 3 * x.mult) := by
    intro x
    have h1 := mul_le_mul_of_nonneg_left (ha' x).2.2 (Nat.cast_nonneg x.mult : (0 : ℝ) ≤ x.mult)
    rw [map_inv₀, Real.log_inv, mul_div_assoc]
    linarith
  have hI := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => w167635 x
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← hd,
    ← w916062] at hI
  have hF : ∑ w ∈ T, Real.log (w ((b' w).w464261 𝓜 l D v u)) ≤
      -(l * ∑ w ∈ T, (Real.log (w ((v (𝓜.w353116 (b w)))⁻¹)) -
        @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
          (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0)) +
      (D + c + s) * ∑ w ∈ T, n w + W * ∑ w ∈ T, w014643 w := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have hr0 : (0 : ℝ) ≤ @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 := by
      split_ifs
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
    have := (hb' w).2.2.1 _ hr0 fun h => if_pos h
    linarith
  have w517172 : ∑ᶠ w, n w = ∑ w ∈ T, n w := key n fun w hw => (hoff w hw).2
  have htT : ∑ w ∈ T, w014643 w = ∑ w ∈ S, -Real.log (w (m : F)) := by
    rw [← Finset.sum_subset hST fun w _ hw => by rw [htS w, if_neg hw]]
    exact Finset.sum_congr rfl fun w hw => by rw [htS w, if_pos hw]
  have w547309 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have w267308 : (0 : ℝ) ≤ D + c + s := by positivity
  have w740289 : w573637 / A + ∑ w ∈ T, w014643 w ≤ 3 * H / A := by
    rw [htT]
    have h1 : w573637 / A + 2 * (∑ᶠ w, n w) / A = (w573637 + 2 * ∑ᶠ w, n w) / A := by ring
    have h2 : (w573637 + 2 * ∑ᶠ w, n w) / A ≤ 3 * H / A := div_le_div_of_nonneg_right (by linarith) w671926.le
    linarith
  have hW := mul_le_mul_of_nonneg_left w740289 w547309
  have w758293 : (D + c + s) * (w573637 + ∑ w ∈ T, n w) ≤ (D + c + s) * H :=
    mul_le_mul_of_nonneg_left (by linarith) w267308
  linarith

end w439130.w906888.w487073
